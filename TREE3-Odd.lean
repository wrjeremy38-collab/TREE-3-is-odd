import Std
/-!
TREE(3)의 홀수성 • Lean 4.19.0 • Std
Tree3.Core에 세 가지 색의 유한 뿌리 트리와 매장의 정의가 있다.
Tree3.Edits에서 최장 수열의 길이 공식을, Tree3.Existence에서
최장 수열의 존재와 TREE3 % 2 = 1을 증명한다.
마지막 Audit 절에 정리의 형식 및 공리 의존성 확인 명령이 있다.
-/

-- Tree3.Core
/-!
Vertices are numbered 0,...,n in a topological order. Only that initial
segment matters. The root is 0. The meet operation gives lowest common
ancestors. A tree of n+1 vertices can occur at a zero-based index i ≥ n.
-/
namespace Tree3
abbrev Colour := Fin 3

structure Tree where
  n : Nat
  col : Nat → Colour
  meet : Nat → Nat → Nat
  root : ∀ x, x ≤ n → meet 0 x = 0
  idem : ∀ x, x ≤ n → meet x x = x
  comm : ∀ x y, x ≤ n → y ≤ n → meet x y = meet y x
  below : ∀ x y, x ≤ n → y ≤ n → meet x y ≤ x
  assoc : ∀ x y z, x ≤ n → y ≤ n → z ≤ n →
    meet (meet x y) z = meet x (meet y z)
  chain : ∀ x y z, x ≤ n → y ≤ n → z ≤ n →
    meet x z = x → meet y z = y → meet x y = x ∨ meet x y = y

theorem Tree.bound (T : Tree) {x y : Nat} (a : x ≤ T.n) (b : y ≤ T.n) :
    T.meet x y ≤ T.n := Nat.le_trans (T.below x y a b) a

/-- A map need not take the root to the root. -/
def Emb (A B : Tree) : Prop :=
  ∃ f : Nat → Nat, (∀ x, x ≤ A.n → f x ≤ B.n) ∧
    (∀ x y, x ≤ A.n → y ≤ A.n → f x = f y → x = y) ∧
    (∀ x, x ≤ A.n → B.col (f x) = A.col x) ∧
    (∀ x y, x ≤ A.n → y ≤ A.n → B.meet (f x) (f y) = f (A.meet x y))

infix:50 " ≼ " => Emb

theorem Emb.refl (A : Tree) : A ≼ A :=
  ⟨id, fun _ hx => hx, fun _ _ _ _ h => h, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem Emb.trans {A B C : Tree} (ab : A ≼ B) (bc : B ≼ C) : A ≼ C := by
  obtain ⟨f,fb,fi,fc,fm⟩ := ab
  obtain ⟨g,gb,gi,gc,gm⟩ := bc
  refine ⟨fun i => g (f i), fun x hx => gb _ (fb x hx),
    fun x y hx hy e => fi x y hx hy (gi _ _ (fb _ hx) (fb _ hy) e), ?_, ?_⟩
  · intro x hx
    rw [gc _ (fb x hx), fc x hx]
  · intro x y hx hy
    rw [gm _ _ (fb x hx) (fb y hy), fm x y hx hy]

/-- Cardinality comparison for initial segments. -/
theorem pigeon {m n : Nat} (f : Nat → Nat)
    (bd : ∀ i, i < m → f i < n)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j) : m ≤ n := by
  induction m generalizing n f with
  | zero => omega
  | succ m ih =>
    have h := bd m (by omega)
    let g := fun i => if f i = n - 1 then f m else f i
    have neq : ∀ i, i < m → f i ≠ f m := by
      intro i hi eq
      have := inj i m (by omega) (by omega) eq
      omega
    have b : ∀ i, i < m → g i < n - 1 := by
      intro i hi
      have := bd i (by omega)
      have := neq i hi
      dsimp [g]
      split <;> omega
    have j : ∀ i j, i < m → j < m → g i = g j → i = j := by
      intro i j hi hj eq
      apply inj _ _ (by omega) (by omega)
      have ni := neq i hi
      have nj := neq j hj
      dsimp [g] at eq
      split at eq <;> split at eq <;> omega
    have := ih g b j
    omega

theorem Emb.size {A B : Tree} (e : A ≼ B) : A.n ≤ B.n := by
  obtain ⟨f,fb,fi,_⟩ := e
  exact Nat.le_of_succ_le_succ (pigeon (m := A.n+1) (n := B.n+1) f
    (fun x hx => Nat.succ_le_succ (fb x (by omega)))
    (fun x y hx hy => fi x y (by omega) (by omega)))

abbrev Seq := Nat → Tree

structure Good (s : Seq) (N : Nat) : Prop where
  bound : ∀ i, i < N → (s i).n ≤ i
  bad : ∀ i j, i < j → j < N → ¬ s i ≼ s j

def Longest (s : Seq) (N : Nat) : Prop :=
  Good s N ∧ ∀ (u : Seq) (m : Nat), Good u m → m ≤ N

/-- Relational specification, neutral about existence of a longest sequence. -/
def IsTREE3 (N : Nat) : Prop := ∃ s, Longest s N

theorem unique {n m} (h : IsTREE3 n) (g : IsTREE3 m) : n = m := by
  obtain ⟨s,hs,ms⟩ := h
  obtain ⟨r,hr,mr⟩ := g
  exact Nat.le_antisymm (mr s n hs) (ms r m hr)

def splice (s : Seq) (i : Nat) (u : Seq) : Seq :=
  fun j => if j < i then s j else u (j-i)

/-- Concatenate bad sequences with an offset in the size budget. -/
theorem Good.append {s u : Seq} {i l : Nat} (h : Good s i)
    (size : ∀ j, j < l → (u j).n ≤ i+j)
    (bad : ∀ a b, a < b → b < l → ¬ u a ≼ u b)
    (sep : ∀ a b, a < i → b < l → ¬ s a ≼ u b) :
    Good (splice s i u) (i+l) := by
  constructor
  · intro j hj
    unfold splice
    split
    · exact h.bound _ (by omega)
    · have := size (j-i) (by omega)
      omega
  · intro a b ab bl
    unfold splice
    by_cases j : b < i
    · simp only [if_pos j, if_pos (show a < i by omega)]
      exact h.bad _ _ ab j
    rw [if_neg j]
    split
    · exact sep _ _ (by omega) (by omega)
    · exact bad _ _ (by omega) (by omega)

theorem Good.cut {s : Seq} {n i : Nat} (h : Good s n) (hi : i ≤ n) :
    Good s i :=
  ⟨fun j hj => h.bound j (by omega), fun j k jk hk => h.bad j k jk (by omega)⟩

end Tree3

-- Tree3.Closure
namespace Tree3
variable {s : Seq} {N : Nat}

def Free (s : Seq) (i : Nat) (X : Tree) : Prop :=
  ∀ j, j < i → ¬ s j ≼ X

def insertAt (s : Seq) (i : Nat) (X : Tree) : Seq :=
  fun j => if j < i then s j else if j = i then X else s (j-1)

theorem Good.insert (h : Good s N) {i : Nat} (hi : i ≤ N)
    {X : Tree} (sz : X.n ≤ i) (fr : Free s i X)
    (late : ∀ j, i ≤ j → j < N → ¬ X ≼ s j) :
    Good (insertAt s i X) (N+1) := by
  constructor
  · intro j hj
    unfold insertAt
    split
    · exact h.bound j (by omega)
    split
    · omega
    · have := h.bound (j-1) (by omega)
      omega
  · intro j k jk hk
    unfold insertAt
    split <;> split
    · exact h.bad _ _ jk (by omega)
    · split
      · exact fr _ (by omega)
      · exact h.bad _ _ (by omega) (by omega)
    · split
      · omega
      · split
        · omega
        · exact late _ (by omega) (by omega)
    · split
      · omega
      · split
        · omega
        · exact h.bad _ _ (by omega) (by omega)

theorem Longest.blocked (h : Longest s N) {i : Nat} (hi : i ≤ N)
    {X : Tree} (sz : X.n ≤ i) (fr : Free s i X) :
    ∃ j, i ≤ j ∧ j < N ∧ X ≼ s j := by
  apply Classical.byContradiction
  intro no
  have r := h.2 _ _ (h.1.insert hi sz fr
    (fun j a b e => no ⟨j,a,b,e⟩))
  omega

/-- The first term below X can be no smaller than X up to mutual embedding. -/
theorem Longest.saturated (h : Longest s N) {i : Nat} (hi : i ≤ N)
    {X : Tree} (sz : X.n ≤ i) (fr : Free s i X) :
    ∃ j, i ≤ j ∧ j < N ∧ X ≼ s j ∧ s j ≼ X := by
  suffices aux : ∀ r k : Nat, N = k+r → Free s k X → i ≤ k →
      ∃ j, k ≤ j ∧ j < N ∧ X ≼ s j ∧ s j ≼ X from
    aux (N-i) i (by omega) fr (by omega)
  intro r
  induction r with
  | zero =>
    intro k eq fk ik
    obtain ⟨j,a,b,_⟩ := h.blocked (i:=k) (by omega) (by omega) fk
    omega
  | succ r ih =>
    intro k eq fk ik
    by_cases e : s k ≼ X
    · obtain ⟨j,a,b,t⟩ := h.blocked (i:=k) (by omega) (by omega) fk
      have jk : j = k := by
        by_cases z : k < j
        · exact False.elim (h.1.bad k j z b (e.trans t))
        · omega
      subst j
      exact ⟨k,by omega,b,t,e⟩
    · have f : Free s (k+1) X := by
        intro j hj
        by_cases w : j = k
        · subst j; exact e
        · exact fk j (by omega)
      obtain ⟨j,a,b,c,d⟩ := ih (k+1) (by omega) f (by omega)
      exact ⟨j,by omega,b,c,d⟩

theorem Longest.subtree (h : Longest s N) {i} (hi : i < N)
    {X : Tree} (e : X ≼ s i) (proper : ¬ s i ≼ X) :
    ∃ j, i < j ∧ j < N ∧ X ≼ s j ∧ s j ≼ X := by
  have sz := Nat.le_trans e.size (h.1.bound _ hi)
  have f : Free s (i+1) X := by
    intro j hj r
    by_cases a : j = i
    · subst j; exact proper r
    · exact h.1.bad j i (by omega) hi (r.trans e)
  exact h.saturated (i:=i+1) (by omega) (by omega) f

theorem Longest.subtreeAt (h : Longest s N) {i} (hi : i < N)
    {X : Tree} (e : X ≼ s i) :
    ∃ j, i ≤ j ∧ j < N ∧ X ≼ s j ∧ s j ≼ X := by
  by_cases b : s i ≼ X
  · exact ⟨i, Nat.le_refl _,hi,e,b⟩
  obtain ⟨j,a,c,d,f⟩ := h.subtree hi e b
  exact ⟨j,by omega,c,d,f⟩

end Tree3

-- Tree3.Shapes
namespace Tree3

/-- A path is monochromatic. A star may use a second colour for its leaves. -/
structure Shape where
  line : Bool
  root : Colour
  leaf : Colour
  uniform : line = true → root = leaf

namespace Shape
variable (r : Shape)

def joint (x y : Nat) : Nat :=
  if r.line then min x y else if x = y then x else 0

def colour (x : Nat) : Colour := if x = 0 then r.root else r.leaf

def tree (k : Nat) : Tree where
  n := k
  col := r.colour
  meet := r.joint
  root := by
    intro x _
    unfold joint
    split <;> try split
    all_goals omega
  idem := by
    intro x _
    unfold joint
    split <;> try split
    all_goals omega
  comm := by
    intro x y _ _
    unfold joint
    split
    · omega
    · split <;> split <;> omega
  below := by
    intro x y _ _
    unfold joint
    split
    · omega
    · split <;> omega
  assoc := by
    intro x y z _ _ _
    cases h : r.line <;> simp only [joint,h,Bool.false_eq_true,if_false,if_true]
    · repeat' first | split | omega
    · omega
  chain := by
    intro x y z _ _ _
    cases h : r.line <;> simp only [joint,h,Bool.false_eq_true,if_false,if_true]
    · repeat' first | split | omega
    · omega

@[simp] theorem size (k) : (r.tree k).n = k := rfl

def Fits (X : Tree) : Prop :=
  (∀ x, x ≤ X.n → X.col x = r.colour x) ∧
  (∀ x y, x ≤ X.n → y ≤ X.n → X.meet x y = r.joint x y)

theorem fits (k) : r.Fits (r.tree k) :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem compare {X Y : Tree} (hx : r.Fits X) (hy : r.Fits Y)
    (le : X.n ≤ Y.n) : X ≼ Y := by
  refine ⟨id, fun i hi => Nat.le_trans hi le, fun _ _ _ _ he => he, ?_, ?_⟩
  · intro i hi
    exact (hy.1 i (by omega)).trans (hx.1 i hi).symm
  · intro i j hi hj
    exact (hy.2 i j (by omega) (by omega)).trans (hx.2 i j hi hj).symm

theorem mono {i j} (h : i ≤ j) : r.tree i ≼ r.tree j :=
  r.compare (r.fits i) (r.fits j) h

/-- The sole extra singleton possible under a mixed star. -/
def Extra (X : Tree) : Prop := r.root ≠ r.leaf ∧ X.n = 0 ∧ X.col 0 = r.leaf
def delta : Nat := if r.root = r.leaf then 0 else 1

theorem line_colour (h : r.line = true) (x) : r.colour x = r.leaf := by
  simp [colour, r.uniform h]

/-- Classification of the entire principal down-set. -/
theorem classify {X : Tree} {k} (e : X ≼ r.tree k) : r.Fits X ∨ r.Extra X := by
  obtain ⟨f,_,fi,fc,fm⟩ := e
  change ∀ i, i ≤ X.n → r.colour (f i) = X.col i at fc
  change ∀ i j, i ≤ X.n → j ≤ X.n → r.joint (f i) (f j) = f (X.meet i j) at fm
  have z : 0 ≤ X.n := Nat.zero_le _
  by_cases line : r.line = true
  · left
    constructor
    · intro i hi
      rw [← fc i hi,r.line_colour line,r.line_colour line]
    · intro i j hi hj
      have p := fm i j hi hj
      have m := X.bound hi hj
      have l := X.below i j hi hj
      have s := X.below j i hj hi
      rw [X.comm j i hj hi] at s
      simp only [joint,line,if_true] at p ⊢
      have a : X.meet i j = i ∨ X.meet i j = j := by
        by_cases b : f i ≤ f j
        · left; apply fi _ _ m hi; omega
        · right; apply fi _ _ m hj; omega
      omega
  · by_cases p : f 0 = 0
    · left
      constructor
      · intro i hi
        rw [← fc i hi]
        have a : f i = 0 ↔ i = 0 := ⟨fun b => fi i 0 hi z (b.trans p.symm),
          fun b => by rw [b,p]⟩
        simp only [colour,a]
      · intro i j hi hj
        have m := fm i j hi hj
        by_cases a : i = j
        · subst j; simp [X.idem i hi,joint,line]
        have b : f i ≠ f j := fun h => a (fi _ _ hi hj h)
        simp only [joint,line,b,a,if_false] at m ⊢
        exact fi _ _ (X.bound hi hj) z (m.symm.trans p.symm)
    · have sn : X.n = 0 := by
        apply Classical.byContradiction
        intro hn
        have q := fm 0 X.n z (Nat.le_refl _)
        have b : f 0 ≠ f X.n := fun h => hn (fi _ _ z (Nat.le_refl _) h).symm
        simp [joint,line,b,X.root _ (Nat.le_refl _)] at q
        exact p q.symm
      have c : X.col 0 = r.leaf := by rw [← fc 0 z]; simp [colour,p]
      by_cases eq : r.root = r.leaf
      · left
        constructor
        · intro i hi
          have : i = 0 := by omega
          subst i; simp [c,colour,eq]
        · intro i j hi hj
          have : i = 0 := by omega
          have : j = 0 := by omega
          subst i; subst j; simp [X.root 0 z,joint,line]
      · exact Or.inr ⟨eq,sn,c⟩

end Shape
end Tree3

-- Tree3.Tail
namespace Tree3

def one (c : Colour) : Tree := (Shape.mk true c c (fun _ => rfl)).tree 0

theorem single_iff {X Y : Tree} (x : X.n = 0) :
    X ≼ Y ↔ ∃ j, j ≤ Y.n ∧ X.col 0 = Y.col j := by
  constructor
  · rintro ⟨f,b,_,c,_⟩
    exact ⟨f 0,b _ (Nat.zero_le _),(c _ (Nat.zero_le _)).symm⟩
  · rintro ⟨j,hj,c⟩
    refine ⟨fun _ => j, fun _ _ => hj, ?_,?_,?_⟩
    · intros; omega
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact c.symm
    · exact fun _ _ _ _ => Y.idem j hj

theorem first_removed {s : Seq} {N j} (h : Good s N)
    (pos : 0 < j) (hj : j < N) (v : Nat) (hv : v ≤ (s j).n) :
    (s 0).col 0 ≠ (s j).col v := by
  intro eq
  exact h.bad 0 j pos hj ((single_iff (Nat.eq_zero_of_le_zero
    (h.bound _ (by omega)))).2 ⟨v,hv,eq⟩)

namespace Shape
variable (r : Shape)

theorem extra_emb {X : Tree} (ex : r.Extra X) {k} (hk : 0 < k) :
    X ≼ r.tree k := by
  exact (single_iff ex.2.1).2 ⟨1,hk,ex.2.2⟩

theorem extra_same {X Y : Tree} (x : r.Extra X) (y : r.Extra Y) : X ≼ Y :=
  (single_iff x.2.1).2 ⟨0, Nat.zero_le _,x.2.2.trans y.2.2.symm⟩

theorem shrink {X : Tree} {k l} (hk : 0 < k) (e : X ≼ r.tree l) (b : X.n ≤ k) :
    X ≼ r.tree k := by
  rcases r.classify e with x|x
  · exact r.compare x (r.fits _) b
  · exact r.extra_emb x hk

/-- An obstruction to extending a basic tree is either already an obstruction
to its predecessor or contains the next member. -/
theorem alternative {X : Tree} {k l} (hk : 0 < k) (e : X ≼ r.tree l) :
    X ≼ r.tree k ∨ r.tree (k+1) ≼ X := by
  by_cases a : X.n ≤ k
  · exact Or.inl (r.shrink hk e a)
  rcases r.classify e with fit|ex
  · exact Or.inr (r.compare (r.fits _) fit (Nat.lt_of_not_le a))
  · exact Or.inl (r.extra_emb ex hk)

def Peak (s : Seq) (N k : Nat) : Prop :=
  (∃ i, i < N ∧ r.tree k ≼ s i) ∧ (∀ j, j < N → ¬ r.tree (k+1) ≼ s j)

theorem at_peak {s : Seq} {N k} (h : Longest s N) (hk : 0 < k)
    (p : r.Peak s N k) :
    k < N ∧ r.tree k ≼ s k ∧ s k ≼ r.tree k ∧ Free s k (r.tree k) := by
  obtain ⟨⟨i,hi,ei⟩,no⟩ := p
  obtain ⟨j,_,hj,aj,bj⟩ := h.subtreeAt hi ei
  have fj : Free s j (r.tree k) :=
    fun l hl el => h.1.bad _ _ hl hj (el.trans aj)
  have a : k ≤ j := Nat.le_trans aj.size (h.1.bound _ hj)
  have b : j ≤ k := by
    apply Nat.le_of_not_lt
    intro lt
    have fr : Free s j (r.tree (k+1)) := by
      intro l hl e
      exact (r.alternative hk e).elim (fj l hl) (no l (by omega))
    obtain ⟨l,_,hl,e⟩ := h.blocked (i:=j) (X:=r.tree (k+1)) (by omega) lt fr
    exact no l hl e
  obtain rfl : j = k := by omega
  exact ⟨hj,aj,bj,fj⟩

/-- Sequence from size k+1 down to the centre singleton, followed by
the leaf singleton only in the mixed case. -/
def tail (k : Nat) : Seq :=
  fun j => if j ≤ k then r.tree (k-j) else one r.leaf

theorem delta_bound : r.delta ≤ 1 := by unfold delta; split <;> omega

theorem tail_size (k j) : (r.tail k j).n ≤ k := by
  unfold tail
  split
  · simp
  · exact Nat.zero_le _

theorem tail_down {k} (hk : 0 < k) (j) : r.tail k j ≼ r.tree k := by
  unfold tail
  split
  · exact r.mono (Nat.sub_le k j)
  · exact (single_iff (show (one r.leaf).n = 0 from rfl)).2 ⟨1,hk,rfl⟩

theorem tail_bad {k i j} (a : i < j) (b : j < k+1+r.delta) :
    ¬ r.tail k i ≼ r.tail k j := by
  have := r.delta_bound
  have ik : i ≤ k := by omega
  unfold tail
  rw [if_pos ik]
  split
  · intro e
    have := e.size
    simp only [size] at this
    omega
  · intro e
    have d : r.root ≠ r.leaf := by
      intro eq
      have : r.delta = 0 := by simp [delta,eq]
      omega
    obtain ⟨f,fb,_,c,_⟩ := e
    have h0 : f 0 ≤ 0 := fb 0 (Nat.zero_le _)
    have e0 := c 0 (Nat.zero_le _)
    rw [Nat.eq_zero_of_le_zero h0] at e0
    exact d e0.symm

/-- The root singleton and the leaf singleton must have different codes.
For a mixed star use code k+1 for the latter. -/
def slot (k : Nat) (X : Tree) : Nat :=
  if X.col 0 = r.root then X.n else k+1

theorem slot_fit {X} (k) (h : r.Fits X) : r.slot k X = X.n :=
  if_pos (show X.col 0 = r.root from h.1 _ (Nat.zero_le _))

theorem slot_extra {X} (k) (h : r.Extra X) : r.slot k X = k+1 :=
  if_neg (fun e => h.1 (e.symm.trans h.2.2))

theorem slot_lt {X k} (e : X ≼ r.tree k) : r.slot k X < k+1+r.delta := by
  have a : X.n ≤ k := e.size
  rcases r.classify e with fit|ex
  · rw [r.slot_fit k fit]; omega
  · have d : r.delta = 1 := if_neg ex.1
    rw [r.slot_extra k ex]; omega

theorem slot_emb {X Y k} (ex : X ≼ r.tree k) (ey : Y ≼ r.tree k)
    (eq : r.slot k X = r.slot k Y) : X ≼ Y := by
  have a : X.n ≤ k := ex.size
  have b : Y.n ≤ k := ey.size
  rcases r.classify ex with x|x <;> rcases r.classify ey with y|y
  · rw [r.slot_fit k x,r.slot_fit k y] at eq
    exact r.compare x y (by omega)
  · rw [r.slot_fit k x,r.slot_extra k y] at eq
    omega
  · rw [r.slot_extra k x,r.slot_fit k y] at eq
    omega
  · exact r.extra_same x y
end Shape
end Tree3

-- Tree3.Extremal
namespace Tree3
namespace Shape
variable (r : Shape) {s : Seq} {k N : Nat}

def Exception (s : Seq) (k N i : Nat) : Prop :=
  k ≤ i ∧ i < N ∧ ¬ s i ≼ r.tree k

def gap (k N : Nat) : Nat := N - (2*k+1+r.delta)

/-- Once a prefix avoids all sizes of a family, it can always be completed. -/
theorem complete {u : Seq} {m} (hm : 0 < m) (g : Good u m)
    (fr : Free u m (r.tree m)) :
    Good (splice u m (r.tail m)) (m+(m+1+r.delta)) := by
  apply g.append
  · intro j _
    exact Nat.le_trans (r.tail_size m j) (by omega)
  · intro i j ij hj
    exact r.tail_bad ij hj
  · intro i j hi _ e
    exact fr i hi (e.trans (r.tail_down hm j))

theorem lower (h : Longest s N) (hk : 0 < k) (p : r.Peak s N k) :
    2*k+1+r.delta ≤ N := by
  obtain ⟨a,_,_,f⟩ := r.at_peak h hk p
  have := h.2 _ _ (r.complete hk (h.1.cut (Nat.le_of_lt a)) f)
  omega

/-- Any q exceptions that fit at position k can be followed by a basic
tail, paying for each extra term twice. -/
theorem twice (h : Longest s N) (hk : 0 < k) (p : r.Peak s N k)
    (q : Nat) (f : Nat → Nat)
    (ok : ∀ i, i < q → r.Exception s k N (f i))
    (sz : ∀ i, i < q → (s (f i)).n ≤ k+i)
    (bad : ∀ i j, i < j → j < q → ¬ s (f i) ≼ s (f j)) :
    2*q ≤ r.gap k N := by
  obtain ⟨kn,_,_,fr⟩ := r.at_peak h hk p
  let u := fun i => s (f i)
  have g : Good (splice s k u) (k+q) := by
    apply (h.1.cut (Nat.le_of_lt kn)).append sz bad
    intro i j hi hj
    obtain ⟨a,b,_⟩ := ok j hj
    exact h.1.bad i (f j) (by omega) b
  have free : Free (splice s k u) (k+q) (r.tree (k+q)) := by
    intro i hi e
    unfold splice at e
    split at e
    · exact (r.alternative hk e).elim (fr i (by omega)) (p.2 i (by omega))
    · obtain ⟨_,b,c⟩ := ok (i-k) (by omega)
      exact (r.alternative hk e).elim c (p.2 _ b)
  have := h.2 _ _ (r.complete (by omega) g free)
  unfold gap
  omega

theorem upper (h : Good s N) (kn : k ≤ N)
    (all : ∀ j, k ≤ j → j < N → s j ≼ r.tree k) :
    N ≤ 2*k+1+r.delta := by
  let f := fun i => r.slot k (s (k+i))
  have e : ∀ i, i < N-k → s (k+i) ≼ r.tree k :=
    fun i hi => all (k+i) (by omega) (by omega)
  have inc : ∀ i j, i < j → j < N-k → f i ≠ f j := by
    intro i j ij hj eq
    exact h.bad (k+i) (k+j) (by omega) (by omega)
      (r.slot_emb (e i (by omega)) (e j hj) eq)
  have a := pigeon (m:=N-k) (n:=k+1+r.delta) f
    (fun i hi => r.slot_lt (e i hi)) (by
      intro i j hi hj eq
      by_cases l : i < j
      · exact False.elim (inc _ _ l hj eq)
      by_cases l' : j < i
      · exact False.elim (inc _ _ l' hi eq.symm)
      omega)
  omega

theorem exact_length (h : Longest s N) (hk : 0 < k) (p : r.Peak s N k)
    (clean : ∀ i, ¬ r.Exception s k N i) :
    N = 2*k+1+r.delta := by
  apply Nat.le_antisymm _ (r.lower h hk p)
  have kn := (r.at_peak h hk p).1
  exact r.upper h.1 (by omega)
    (fun i a b => Classical.byContradiction (fun c => clean i ⟨a,b,c⟩))

theorem zero_iff (h : Longest s N) (hk : 0 < k) (p : r.Peak s N k) :
    r.gap k N = 0 ↔ ∀ i, ¬ r.Exception s k N i := by
  constructor
  · intro z i ex
    obtain ⟨kn,_,_,f⟩ := r.at_peak h hk p
    have lo := r.lower h hk p
    have eq : N = k+(k+1+r.delta) := by unfold gap at z; omega
    -- Every slot is occupied by a term, by saturation. Use a single
    -- exception even if it is large, after counting the occupied slots.
    have ei := ex.1
    have fin := ex.2.1
    have existsAt : ∀ j, ∃ l, j < k+1+r.delta →
        k ≤ l ∧ l < N ∧ r.tail k j ≼ s l ∧ s l ≼ r.tail k j := by
      intro j
      obtain ⟨l,a,b,c,d⟩ := h.saturated (i:=k) (Nat.le_of_lt kn)
        (r.tail_size k j) (fun t ht u => f t ht (u.trans (r.tail_down hk j)))
      exact ⟨l,fun _ => ⟨a,b,c,d⟩⟩
    let pos := fun j => Classical.choose (existsAt j)
    have spec := fun j => Classical.choose_spec (existsAt j)
    let g := fun j => if j < k+1+r.delta then pos j - k else i-k
    have bd : ∀ j, j < k+1+r.delta+1 → g j < N-k := by
      intro j _
      unfold g
      split
      · rename_i a
        have b : pos j < N := (spec j a).2.1
        omega
      · omega
    have sep : ∀ j l, j < l → l < k+1+r.delta+1 → g j ≠ g l := by
      intro j l jl hl same
      have y : j < k+1+r.delta := by omega
      obtain ⟨a,_,c,d⟩ := spec j y
      change k ≤ pos j at a
      change r.tail k j ≼ s (pos j) at c
      change s (pos j) ≼ r.tail k j at d
      unfold g at same
      rw [if_pos y] at same
      split at same
      · rename_i b
        have al : k ≤ pos l := (spec l b).1
        have xl : s (pos l) ≼ r.tail k l := (spec l b).2.2.2
        rw [show pos j = pos l by omega] at c
        exact r.tail_bad jl b (c.trans xl)
      · rw [show pos j = i by omega] at d
        exact ex.2.2 (d.trans (r.tail_down hk j))
    have cnt := pigeon g bd (by
      intro x y hx hy same
      by_cases a : x < y
      · exact False.elim (sep x y a hy same)
      by_cases b : y < x
      · exact False.elim (sep y x b hx same.symm)
      omega)
    omega
  · intro clean
    unfold gap
    rw [r.exact_length h hk p clean]
    omega
end Shape
end Tree3

-- Tree3.Peak
namespace Tree3

/-- Greatest index satisfying a bounded predicate, without a decidability assumption. -/
theorem largest {P : Nat → Prop} {n : Nat} (hex : ∃ i, i ≤ n ∧ P i) :
    ∃ i, i ≤ n ∧ P i ∧ ∀ j, j ≤ n → P j → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i,a,b⟩ := hex
    exact ⟨i,a,b,fun _ _ _ => by omega⟩
  | succ n ih =>
    by_cases last : P (n+1)
    · exact ⟨n+1,by omega,last,fun _ h _ => h⟩
    have small : ∀ i, i ≤ n+1 → P i → i ≤ n := by
      intro i hi p
      by_cases e : i = n+1
      · subst i; contradiction
      omega
    obtain ⟨i,a,b⟩ := hex
    obtain ⟨j,c,d,e⟩ := ih ⟨i, small i a b,b⟩
    exact ⟨j,by omega,d, fun u v w => e u (small u v w) w⟩

def BasicAt (X : Tree) (n : Nat) := ∃ r : Shape, r.tree n ≼ X

theorem base (X : Tree) : BasicAt X 0 := by
  let c := X.col 0
  refine ⟨⟨true,c,c,fun _ => rfl⟩,?_⟩
  exact (single_iff rfl).2 ⟨0,Nat.zero_le _,rfl⟩

theorem BasicAt.size {X n} (h : BasicAt X n) : n ≤ X.n := by
  obtain ⟨_,e⟩ := h
  exact e.size

theorem has_largest (X : Tree) :
    ∃ i, i ≤ X.n ∧ BasicAt X i ∧ ∀ j, j ≤ X.n → BasicAt X j → j ≤ i :=
  largest ⟨0,Nat.zero_le _,base X⟩

/-- Largest basic size minus one. -/
noncomputable def g (X : Tree) : Nat := Classical.choose (has_largest X)

theorem g_le (X) : g X ≤ X.n := (Classical.choose_spec (has_largest X)).1

theorem realize (X) : BasicAt X (g X) :=
  (Classical.choose_spec (has_largest X)).2.1

theorem BasicAt.le {X n} (h : BasicAt X n) : n ≤ g X :=
  (Classical.choose_spec (has_largest X)).2.2 n h.size h

theorem g_mono {X Y} (e : X ≼ Y) : g X ≤ g Y := by
  obtain ⟨r,h⟩ := realize X
  exact BasicAt.le (X:=Y) (n:=g X) ⟨r,h.trans e⟩

theorem first_pair {X : Tree} (h : 0 < X.n) : BasicAt X 1 := by
  let r : Shape := ⟨false,X.col 0,X.col 1,by simp⟩
  have fit : ∀ i, i ≤ 1 → X.col i = r.colour i := by
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with e|e <;> subst i <;> rfl
  refine ⟨r,id,fun i (hi : i ≤ 1) => Nat.le_trans hi h,fun _ _ _ _ e => e,fit,?_⟩
  intro i j hi hj
  change i ≤ 1 at hi
  change j ≤ 1 at hj
  change X.meet i j = r.joint i j
  have a : i = 0 ∨ i = 1 := by omega
  have b : j = 0 ∨ j = 1 := by omega
  rcases a with a|a <;> rcases b with b|b <;> subst i <;> subst j
  · exact X.root _ (by omega)
  · exact X.root _ (by omega)
  · exact (X.comm _ _ h (Nat.zero_le _)).trans (X.root _ h)
  · exact X.idem _ h

/-- Exhibit a legal start of length four. -/
def demo : Seq := fun i =>
  if i = 0 then one 0
  else if i = 1 then (Shape.mk true 1 1 (fun _ => rfl)).tree 1
  else if i = 2 then one 1 else one 2

theorem demo_ok : Good demo 4 := by
  constructor
  · intro i hi
    unfold demo
    split <;> try split <;> try split
    all_goals simp [one] <;> omega
  · intro i j ij j4 e
    have size := e.size
    obtain ⟨f,b,_,c,_⟩ := e
    have a := c 0 (Nat.zero_le _)
    have z := b 0 (Nat.zero_le _)
    have i0 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have j0 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases i0 with i0|i0|i0 <;> rcases j0 with j0|j0|j0 <;> subst i <;> subst j <;>
      first | omega | (simp [demo, one, Shape.tree, Shape.colour] at size a z <;> omega)

theorem peak_exists {s N} (h : Longest s N) :
    ∃ r : Shape, ∃ k, 0 < k ∧ r.Peak s N k ∧ ∀ j, j < N → g (s j) ≤ k := by
  have n4 := h.2 _ _ demo_ok
  have rich : ∃ i, i < N ∧ 0 < (s i).n := by
    apply Classical.byContradiction
    intro no
    have sz : ∀ i, i < N → (s i).n = 0 := by
      intro i a
      have hzero : ¬ 0 < (s i).n := fun b => no ⟨i,a,b⟩
      omega
    let f := fun i => ((s i).col 0).val
    have sep : ∀ i j, i < j → j < N → f i ≠ f j := by
      intro i j ij jn he
      exact h.1.bad _ _ ij jn ((single_iff (sz i (by omega))).2
        ⟨0,Nat.zero_le _,Fin.ext he⟩)
    have l := pigeon (m:=N) (n:=3) f (fun i _ => ((s i).col 0).isLt) (by
      intro i j a b eq
      by_cases x : i < j
      · exact False.elim (sep _ _ x b eq)
      by_cases y : j < i
      · exact False.elim (sep _ _ y a eq.symm)
      omega)
    omega
  obtain ⟨i,a,b⟩ := rich
  let P := fun k => ∃ j, j < N ∧ BasicAt (s j) k
  obtain ⟨k,_,⟨j,d,r,e⟩,top⟩ := largest (P:=P) (n:=N)
    ⟨1,by omega,i,a,first_pair b⟩
  have bound : ∀ l, l < N → g (s l) ≤ k := by
    intro l hl
    have := h.1.bound l hl
    have := g_le (s l)
    exact top _ (by omega) ⟨l,hl,realize _⟩
  refine ⟨r,k,top 1 (by omega) ⟨i,a,first_pair b⟩,⟨⟨j,d,e⟩,?_⟩,bound⟩
  intro l hl el
  have eq : k+1 ≤ g (s l) := BasicAt.le ⟨r,el⟩
  have := bound l hl
  omega

end Tree3

-- Tree3.Count
namespace Tree3
open Classical

/-- Count and enumerate sets of positions within a finite horizon. -/
noncomputable def indices (n : Nat) (P : Nat → Prop) :=
  (List.range n).filter (fun i => decide (P i))

noncomputable def count (n : Nat) (P : Nat → Prop) := (indices n P).length

noncomputable def atIdx (n : Nat) (P : Nat → Prop) (j : Nat) :=
  (indices n P)[j]?.getD 0

variable {n : Nat} {P Q : Nat → Prop}

theorem idx_mem {i} : i ∈ indices n P ↔ i < n ∧ P i := by simp [indices]

theorem idx_eq {j} (a : j < count n P) :
    atIdx n P j = (indices n P)[j]'a := by
  unfold atIdx
  rw [List.getElem?_eq_getElem a]
  rfl

theorem idx_spec {i} (a : i < count n P) : atIdx n P i < n ∧ P (atIdx n P i) := by
  rw [idx_eq a]
  exact idx_mem.mp (List.getElem_mem _)

theorem idx_strict {i j} (a : i < j) (b : j < count n P) :
    atIdx n P i < atIdx n P j := by
  have c := Nat.lt_trans a b
  rw [idx_eq c, idx_eq b]
  exact List.pairwise_iff_getElem.mp
    (List.Pairwise.filter _ List.pairwise_lt_range) i j c b a

theorem idx_inj {i j} (a : i < count n P) (b : j < count n P)
    (e : atIdx n P i = atIdx n P j) : i = j := by
  by_cases c : i < j
  · have := idx_strict c b; omega
  by_cases d : j < i
  · have := idx_strict d a; omega
  omega

theorem idx_onto {i} (a : i < n) (h : P i) :
    ∃ j, j < count n P ∧ atIdx n P j = i := by
  obtain ⟨j,b,c⟩ := List.mem_iff_getElem.mp (idx_mem.mpr ⟨a,h⟩)
  exact ⟨j,b,(idx_eq b).trans c⟩

theorem count_in {m} (f : Nat → Nat) (hf : ∀ i, i < m → f i < n ∧ P (f i))
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j) :
    m ≤ count n P := by
  have pick : ∀ i, ∃ j, i < m → j < count n P ∧ atIdx n P j = f i := by
    intro i
    by_cases t : i < m
    · obtain ⟨j,b,c⟩ := idx_onto (hf i t).1 (hf i t).2
      exact ⟨j, fun _ => ⟨b,c⟩⟩
    · exact ⟨0,fun h => False.elim (t h)⟩
  apply pigeon (fun i => choose (pick i)) (fun i hi => (choose_spec (pick i) hi).1)
  intro i j a b e
  apply inj i j a b
  exact (choose_spec (pick i) a).2.symm.trans
    ((congrArg (atIdx n P) e).trans (choose_spec (pick j) b).2)

theorem count_out (m : Nat) (f : Nat → Nat)
    (bound : ∀ i, i < n → P i → f i < m)
    (inj : ∀ i j, i < n → j < n → P i → P j → f i = f j → i = j) :
    count n P ≤ m := by
  apply pigeon (fun i => f (atIdx n P i))
  · intro i hi; exact bound _ (idx_spec hi).1 (idx_spec hi).2
  · intro i j a b h
    exact idx_inj a b (inj _ _ (idx_spec a).1 (idx_spec b).1
      (idx_spec a).2 (idx_spec b).2 h)

theorem count_mono (h : ∀ i, i < n → P i → Q i) : count n P ≤ count n Q :=
  count_in (atIdx n P)
    (fun _ a => ⟨(idx_spec a).1,h _ (idx_spec a).1 (idx_spec a).2⟩)
    (fun _ _ a b => idx_inj a b)

theorem count_split (n) (P Q : Nat → Prop) :
    count n P = count n (fun i => P i ∧ Q i) + count n (fun i => P i ∧ ¬Q i) := by
  unfold count indices
  induction List.range n with
  | nil => simp
  | cons a l ih =>
    by_cases x : P a <;> by_cases y : Q a <;>
      simp [List.filter_cons,x,y] at ih ⊢ <;> rw [ih] <;> omega

theorem count_union {R : Nat → Prop} (h : ∀ i, i < n → P i → Q i ∨ R i) :
    count n P ≤ count n Q + count n R := by
  rw [count_split n P Q]
  exact Nat.add_le_add (count_mono (fun _ _ a => a.2))
    (count_mono (fun i hi a => (h i hi a.1).resolve_left a.2))

theorem count_all (n) : count n (fun _ => True) = n := by
  unfold count indices
  rw [List.filter_eq_self.mpr (by simp), List.length_range]

theorem count_pos {i} (b : i < n) (h : P i) : 0 < count n P := by
  obtain ⟨j,a,_⟩ := idx_onto b h
  omega

theorem witness {P : Nat → Prop} (a : 0 < count n P) :
    ∃ i, i < n ∧ P i := ⟨_,idx_spec a⟩
end Tree3

-- Tree3.Counting
namespace Tree3
open Classical

theorem count_suffix {k n} (le : k ≤ n) : count n (fun i => k ≤ i) = n-k := by
  apply Nat.le_antisymm
  · apply count_out _ (fun i => i-k)
    · intro i hi a; omega
    · intro i j hi hj a b e; omega
  · apply count_in (fun i => i+k)
    · intro i hi; constructor <;> omega
    · intros; omega

namespace Shape
variable (r : Shape) {s : Seq} {k N : Nat}

theorem ideal_count (h : Longest s N) (hk : 0 < k) (p : r.Peak s N k) :
    count N (fun i => k ≤ i ∧ s i ≼ r.tree k) = k+1+r.delta := by
  apply Nat.le_antisymm
  · apply count_out _ (fun i => r.slot k (s i))
    · exact fun _ _ a => r.slot_lt a.2
    · intro i j hi hj a b e
      by_cases l : i < j
      · exact False.elim (h.1.bad i j l hj (r.slot_emb a.2 b.2 e))
      by_cases m : j < i
      · exact False.elim (h.1.bad j i m hi (r.slot_emb b.2 a.2 e.symm))
      omega
  · obtain ⟨kn,_,_,fr⟩ := r.at_peak h hk p
    have sat := fun i => h.saturated (i:=k) (Nat.le_of_lt kn) (r.tail_size k i)
      (fun j hj e => fr _ hj (e.trans (r.tail_down hk i)))
    let pos := fun i => choose (sat i)
    have spec : ∀ i, k ≤ pos i ∧ pos i < N ∧ r.tail k i ≼ s (pos i) ∧
        s (pos i) ≼ r.tail k i := fun i => choose_spec (sat i)
    apply count_in pos
    · exact fun i _ => ⟨(spec i).2.1,(spec i).1,
        (spec i).2.2.2.trans (r.tail_down hk i)⟩
    · have diff : ∀ i j, i < j → j < k+1+r.delta → pos i ≠ pos j := by
        intro i j ij hj eq
        have t := (spec i).2.2.1
        rw [eq] at t
        exact r.tail_bad ij hj (t.trans (spec j).2.2.2)
      intro i j a b e
      by_cases l : i < j
      · exact False.elim (diff _ _ l b e)
      by_cases m : j < i
      · exact False.elim (diff _ _ m a e.symm)
      omega

theorem exception_count (h : Longest s N) (hk : 0 < k) (p : r.Peak s N k) :
    N = 2*k+1+r.delta + count N (r.Exception s k N) := by
  have a := (r.at_peak h hk p).1
  have b := count_split N (fun i => k ≤ i) (fun i => s i ≼ r.tree k)
  rw [count_suffix (Nat.le_of_lt a),r.ideal_count h hk p] at b
  have c : count N (r.Exception s k N) =
      count N (fun i => k ≤ i ∧ ¬ s i ≼ r.tree k) :=
    Nat.le_antisymm (count_mono (fun _ _ u => ⟨u.1,u.2.2⟩))
      (count_mono (fun _ hi u => ⟨u.1,hi,u.2⟩))
  omega

/-- Small exceptions in the original order can be scheduled immediately. -/
theorem half_small (h : Longest s N) (hk : 0 < k) (p : r.Peak s N k) :
    2*count N (fun i => r.Exception s k N i ∧ (s i).n ≤ k) ≤
    count N (r.Exception s k N) := by
  let P := fun i => r.Exception s k N i ∧ (s i).n ≤ k
  have c : r.gap k N = count N (r.Exception s k N) := by
    have := r.exception_count h hk p
    unfold gap; omega
  rw [← c]
  apply r.twice h hk p _ (atIdx N P)
  · exact fun i hi => (idx_spec hi).2.1
  · intro i hi
    exact Nat.le_trans (idx_spec hi).2.2 (by omega)
  · intro i j a b
    exact h.1.bad _ _ (idx_strict a b) (idx_spec b).1

/-- Schedule a group with high g and then a group with low g. -/
theorem two_groups (h : Longest s N) (hk : 0 < k) (p : r.Peak s N k)
    (P Q : Nat → Prop) (t : Nat)
    (hp : ∀ i, i < N → P i → r.Exception s k N i ∧ (s i).n ≤ k ∧ t ≤ g (s i))
    (hq : ∀ i, i < N → Q i → r.Exception s k N i ∧ (s i).n ≤ k + count N P ∧ g (s i) < t) :
    2*(count N P + count N Q) ≤ count N (r.Exception s k N) := by
  let a := count N P
  let b := count N Q
  let f := fun i => if i < a then atIdx N P i else atIdx N Q (i-a)
  have x : ∀ i, i < a → r.Exception s k N (atIdx N P i) ∧
      (s (atIdx N P i)).n ≤ k ∧ t ≤ g (s (atIdx N P i)) :=
    fun i hi => hp _ (idx_spec hi).1 (idx_spec hi).2
  have y : ∀ j, j < b → r.Exception s k N (atIdx N Q j) ∧
      (s (atIdx N Q j)).n ≤ k+a ∧ g (s (atIdx N Q j)) < t :=
    fun i hi => hq _ (idx_spec hi).1 (idx_spec hi).2
  have c : count N (r.Exception s k N) = r.gap k N := by
    have := r.exception_count h hk p
    unfold gap; omega
  rw [c]
  apply r.twice h hk p (a+b) f
  · intro i hi
    unfold f
    split
    · exact (x _ (by omega)).1
    · exact (y _ (by omega)).1
  · intro i hi
    unfold f
    split
    · exact Nat.le_trans (x _ (by omega)).2.1 (by omega)
    · exact Nat.le_trans (y _ (by omega)).2.1 (by omega)
  · intro i j ij hj
    unfold f
    split <;> split
    · exact h.1.bad _ _ (idx_strict ij (by assumption)) (idx_spec (by assumption)).1
    · intro e
      have lo := (x i (by omega)).2.2
      have hi := (y (j-a) (by omega)).2.2
      have := g_mono e
      omega
    · omega
    · have b' : j-a < count N Q := by change j-a < b; omega
      exact h.1.bad _ _ (idx_strict (by omega) b') (idx_spec b').1

end Shape
end Tree3

-- Tree3.Compression
namespace Tree3
open Classical

/-- Packing a bounded second coordinate. -/
theorem pack_lt {a b m n : Nat} (x : a < m) (y : b < n) :
    n*a+b < n*m := by
  have := Nat.mul_le_mul_left n (show a+1 ≤ m from x)
  rw [Nat.mul_succ] at this
  omega

theorem pack_eq {a b x y n : Nat} (hx : x < n) (hy : y < n)
    (h : n*a+x = n*b+y) : a = b ∧ x = y := by
  have e := congrArg (fun t => t % n) h
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at e
  have p := Nat.le_of_mul_le_mul_left (show n*a ≤ n*b by omega) (by omega)
  have q := Nat.le_of_mul_le_mul_left (show n*b ≤ n*a by omega) (by omega)
  exact ⟨by omega,e⟩

theorem rectangular {P Q : Nat → Prop} {N L D : Nat} (lpos : 0 < L)
    (out tag : Nat → Nat → Nat)
    (outputs : ∀ i x, P i → x < L → out i x < N ∧ Q (out i x) ∧ tag i x < D)
    (unique : ∀ i j x y, P i → P j → x < L → y < L →
       out i x = out j y → tag i x = tag j y → i = j ∧ x = y) :
    count N P * L ≤ D * count N Q := by
  have get : ∀ i x, ∃ a, P i → x < L → a < count N Q ∧ atIdx N Q a = out i x := by
    intro i x
    by_cases h : P i ∧ x < L
    · have z := outputs i x h.1 h.2
      obtain ⟨a,b,c⟩ := idx_onto z.1 z.2.1
      exact ⟨a,fun _ _ => ⟨b,c⟩⟩
    · exact ⟨0,fun b c => False.elim (h ⟨b,c⟩)⟩
  let u := fun t => atIdx N P (t / L)
  let v := fun t => t % L
  let f := fun t => choose (get (u t) (v t))
  have ub : ∀ t, t < count N P * L → t / L < count N P :=
    fun _ h => (Nat.div_lt_iff_lt_mul lpos).2 h
  have vb : ∀ t, v t < L := fun t => Nat.mod_lt t lpos
  have hit : ∀ t, t < count N P * L → P (u t) := fun t h => (idx_spec (ub t h)).2
  have ok : ∀ t, t < count N P * L → f t < count N Q ∧
      atIdx N Q (f t) = out (u t) (v t) :=
    fun t h => choose_spec (get _ _) (hit t h) (vb t)
  have bound : ∀ t, t < count N P * L → tag (u t) (v t) < D :=
    fun t h => (outputs _ _ (hit t h) (vb t)).2.2
  apply pigeon (fun t => D * f t + tag (u t) (v t))
  · exact fun t h => pack_lt (ok t h).1 (bound t h)
  · intro i j a b eq
    obtain ⟨fe,te⟩ := pack_eq (bound i a) (bound j b) eq
    have oe := (ok i a).2.symm.trans ((congrArg (atIdx N Q) fe).trans (ok j b).2)
    obtain ⟨ue,ve⟩ := unique _ _ _ _ (hit i a) (hit j b) (vb i) (vb j) oe te
    have he := idx_inj (ub i a) (ub j b) ue
    change i % L = j % L at ve
    exact (Nat.div_add_mod i L).symm.trans (by rw [he,ve,Nat.div_add_mod])

def Same (X Y : Tree) := X ≼ Y ∧ Y ≼ X

noncomputable def locate (s : Seq) (N : Nat) (X : Tree) :=
  if h : ∃ j, j < N ∧ Same X (s j) then choose h else 0

theorem located {s N i X} (h : Longest s N) (hi : i < N) (e : X ≼ s i) :
    i ≤ locate s N X ∧ locate s N X < N ∧ Same X (s (locate s N X)) := by
  obtain ⟨j,_,b,c,d⟩ := h.subtreeAt hi e
  have hex : ∃ l, l < N ∧ Same X (s l) := ⟨j,b,c,d⟩
  rw [locate,dif_pos hex]
  have t := choose_spec hex
  exact ⟨Nat.le_of_not_lt (fun a => h.1.bad _ _ a hi (t.2.2.trans e)),t⟩

theorem Same.via {X Y Z} (a : Same X Z) (b : Same Y Z) : Same X Y :=
  ⟨a.1.trans b.2,b.1.trans a.2⟩

namespace Shape
variable (r : Shape) {s : Seq} {k N : Nat}

def Big (s : Seq) (k N i : Nat) := r.Exception s k N i ∧ k < (s i).n

def Cut (s : Seq) (k i : Nat) (Y : Tree) :=
  Y ≼ s i ∧ ¬ Y ≼ r.tree k

theorem cut_result {i Y} (h : Longest s N) (e : r.Exception s k N i)
    (c : r.Cut s k i Y) :
    r.Exception s k N (locate s N Y) ∧ Same Y (s (locate s N Y)) := by
  obtain ⟨a,b,t⟩ := located h e.2.1 c.1
  exact ⟨⟨Nat.le_trans e.1 a,b,fun u => c.2 (t.1.trans u)⟩,t⟩

/-- Concrete local obligations from the shortening and enlargement arguments.
All inputs are actual subtrees of terms, with equality up to mutual embedding. -/
structure LocalBounds (s : Seq) (k N : Nat) where
  w : Nat
  L : Nat
  D : Nat
  width : 0 < w
  many : 2 * (D * (4*w)) < L
  cap : ∀ i, i < N → (s i).n ≤ k + w*w
  cut : Nat → Nat → Tree
  tag : Nat → Nat → Nat
  valid : ∀ i j, r.Big s k N i → j < L → r.Cut s k i (cut i j) ∧ tag i j < D
  recover : ∀ i l j m, r.Big s k N i → r.Big s k N l → j < L → m < L →
    Same (cut i j) (cut l m) → tag i j = tag l m → g (s i) = g (s l) →
    i = l ∧ j = m
  grow : Nat → Nat → Tree
  grows : ∀ i j, r.Big s k N i → g (s i) + 2*w ≤ k → j < w*w →
    r.Cut s k i (grow i j) ∧ (grow i j).n ≤ k ∧ g (s i) - w ≤ g (grow i j)
  distinct : ∀ i j m, r.Big s k N i → g (s i) + 2*w ≤ k → j < w*w → m < w*w →
    Same (grow i j) (grow i m) → j = m

def InBand (k w a z : Nat) := (a-w ≤ z ∧ z ≤ a) ∨ (z ≤ k ∧ k < z + 2*w)
def bandTag (k w a z : Nat) := if a-w ≤ z ∧ z ≤ a then a-z else 2*w + (k-z)

theorem bandTag_lt {w a z} (hw : 0 < w) (h : InBand k w a z) :
    bandTag k w a z < 4*w := by
  unfold bandTag InBand at *
  split <;> omega

theorem bandTag_inj {w a z y} (hw : 0 < w) (h : InBand k w a z) (b : InBand k w a y)
    (e : bandTag k w a z = bandTag k w a y) : z = y := by
  unfold bandTag at e
  unfold InBand at h b
  split at e <;> split at e <;> omega

end Shape
end Tree3

-- Tree3.Bands
namespace Tree3.Shape
variable {r : Shape} {s : Seq} {k N : Nat} (b : r.LocalBounds s k N)

theorem narrow (h : Longest s N) (a : Nat) (pos : 0 < count N (r.Exception s k N)) :
    2 * count N (fun i => r.Big s k N i ∧ InBand k b.w a (g (s i))) <
      count N (r.Exception s k N) := by
  let E := r.Exception s k N
  let P := fun i => r.Big s k N i ∧ InBand k b.w a (g (s i))
  let out := fun i j => locate s N (b.cut i j)
  let tag := fun i j => b.D * bandTag k b.w a (g (s i)) + b.tag i j
  have many := b.many
  have C : count N P * b.L ≤ b.D * (4*b.w) * count N E := by
    apply rectangular (by omega) out tag
    · intro i j x y
      obtain ⟨c,d⟩ := b.valid i j x.1 y
      have t := (r.cut_result h x.1.1 c).1
      exact ⟨t.2.1,t,pack_lt (bandTag_lt b.width x.2) d⟩
    · intro i l j m x y u v o e
      obtain ⟨c,d⟩ := b.valid i j x.1 u
      obtain ⟨c',d'⟩ := b.valid l m y.1 v
      obtain ⟨q,t⟩ := pack_eq d d' e
      have si := (r.cut_result h x.1.1 c).2
      have sl := (r.cut_result h y.1.1 c').2
      unfold out at o
      rw [o] at si
      exact b.recover i l j m x.1 y.1 u v (si.via sl) t
        (bandTag_inj b.width x.2 y.2 q)
  have t := Nat.mul_lt_mul_of_pos_right many pos
  rw [Nat.mul_assoc 2, Nat.mul_comm b.L] at t
  change 2*count N P < count N E
  apply Nat.lt_of_mul_lt_mul_right (a:=b.L)
  rw [Nat.mul_assoc 2]
  unfold E at *
  omega

theorem growth_count (h : Longest s N) {i : Nat} (hi : r.Big s k N i)
    (lo : g (s i) + 2*b.w ≤ k) :
    b.w*b.w ≤ count N (fun j => r.Exception s k N j ∧
      (s j).n ≤ k ∧ g (s i)-b.w ≤ g (s j)) := by
  apply count_in (fun j => locate s N (b.grow i j))
  · intro j hj
    obtain ⟨c,d,e⟩ := b.grows i j hi lo hj
    obtain ⟨t,same⟩ := r.cut_result h hi.1 c
    exact ⟨t.2.1,t,Nat.le_trans same.2.size d,Nat.le_trans e (g_mono same.1)⟩
  · intro j m a d e
    have u := (r.cut_result h hi.1 (b.grows i j hi lo a).1).2
    have v := (r.cut_result h hi.1 (b.grows i m hi lo d).1).2
    rw [e] at u
    exact b.distinct i j m hi lo a d (u.via v)

/-- With the local subtree estimates, no other term occurs in the final block. -/
theorem no_exceptions (h : Longest s N) (hk : 0 < k) (p : r.Peak s N k)
    (top : ∀ j, j < N → g (s j) ≤ k) (b : r.LocalBounds s k N) :
    ∀ i, ¬ r.Exception s k N i := by
  intro z ez
  let E := r.Exception s k N
  let A := r.Big s k N
  have pos := count_pos ez.2.1 ez
  have big : count N E ≤ 2*count N A := by
    have cs := count_split N E (fun i => (s i).n ≤ k)
    have t := r.half_small h hk p
    have same : count N (fun i => E i ∧ ¬ (s i).n ≤ k) ≤ count N A :=
      count_mono (fun _ _ v => ⟨v.1,by omega⟩)
    unfold E at *
    omega
  let R := fun a => ∃ i, A i ∧ g (s i) = a ∧ a + 2*b.w ≤ k
  have ex : ∃ a, a ≤ k ∧ R a := by
    apply Classical.byContradiction
    intro no
    have sub : count N A ≤ count N (fun i => A i ∧ InBand k b.w k (g (s i))) := by
      apply count_mono
      intro i hi ai
      have m := top i hi
      exact ⟨ai,Or.inr ⟨m,Nat.lt_of_not_le (fun q => no ⟨_,m,i,ai,rfl,q⟩)⟩⟩
    have t := narrow b h k pos
    unfold A E at *
    omega
  obtain ⟨a,_,⟨i,ai,e,lo⟩,mx⟩ := largest ex
  let P := fun j => E j ∧ (s j).n ≤ k ∧ a-b.w ≤ g (s j)
  let Q := fun j => E j ∧ g (s j) < a-b.w
  let F := fun j => A j ∧ InBand k b.w a (g (s j))
  have enough : b.w*b.w ≤ count N P := by
    have v := growth_count b h ai (by omega)
    rw [e] at v
    exact v
  have both := r.two_groups h hk p P Q (a-b.w) (fun _ _ v => v)
    (fun j hj v => ⟨v.1,Nat.le_trans (b.cap j hj) (by omega),v.2⟩)
  have split : count N E ≤ count N (fun j => P j ∨ Q j) + count N F := by
    apply count_union
    intro j hj ej
    by_cases y : g (s j) < a-b.w
    · exact Or.inl (Or.inr ⟨ej,y⟩)
    by_cases u : (s j).n ≤ k
    · exact Or.inl (Or.inl ⟨ej,u,by omega⟩)
    have m := top j hj
    have z' : A j := ⟨ej,by omega⟩
    refine Or.inr ⟨z',?_⟩
    by_cases t : g (s j) + 2*b.w ≤ k
    · exact Or.inl ⟨by omega,mx _ m ⟨j,z',rfl,t⟩⟩
    · exact Or.inr ⟨m,by omega⟩
  have un : count N (fun j => P j ∨ Q j) ≤ count N P + count N Q :=
    count_union (fun _ _ v => v)
  have thin : 2*count N F < count N E := narrow b h a pos
  change 2*(count N P+count N Q) ≤ count N E at both
  omega
end Tree3.Shape

-- Tree3.Wrap
namespace Tree3

def Pure (z : Colour) (X : Tree) : Prop := ∀ i, i ≤ X.n → X.col i = z

theorem Pure.pull {z X Y} (p : Pure z Y) (e : X ≼ Y) : Pure z X := by
  obtain ⟨f,b,_,c,_⟩ := e
  exact fun i hi => (c _ hi).symm.trans (p _ (b _ hi))

/-- Add a root and p new leaves alongside a single old branch.
Number the old vertices after all the new ones. -/
def graftMeet (p : Nat) (X : Tree) (x y : Nat) : Nat :=
  if p < x ∧ p < y then X.meet (x-(p+1)) (y-(p+1)) + (p+1)
  else if x = y then x else 0

variable (p : Nat) (X : Tree)
theorem graft_id {x} (h : x ≤ X.n+(p+1)) : graftMeet p X x x = x := by
  unfold graftMeet
  split
  · rw [X.idem _ (by omega)]; omega
  · simp

theorem graft_assoc {x y z} (a : x ≤ X.n+(p+1)) (b : y ≤ X.n+(p+1))
    (c : z ≤ X.n+(p+1)) :
    graftMeet p X (graftMeet p X x y) z = graftMeet p X x (graftMeet p X y z) := by
  by_cases h : p < x ∧ p < y ∧ p < z
  · obtain ⟨u,v,w⟩ := h
    have l : p < graftMeet p X x y := by rw [graftMeet,if_pos ⟨u,v⟩]; omega
    have r : p < graftMeet p X y z := by rw [graftMeet,if_pos ⟨v,w⟩]; omega
    conv => lhs; rw [graftMeet, if_pos ⟨l,w⟩, graftMeet, if_pos ⟨u,v⟩]
    conv => rhs; rw [graftMeet, if_pos ⟨u,r⟩, graftMeet, if_pos ⟨v,w⟩]
    rw [        Nat.add_sub_cancel,Nat.add_sub_cancel,X.assoc _ _ _ (by omega) (by omega) (by omega)]
  · unfold graftMeet
    repeat' first | omega | split

def graft (z : Colour) : Tree where
  n := X.n + (p+1)
  col := fun x => if p < x then X.col (x-(p+1)) else z
  meet := graftMeet p X
  root := by
    intro x _
    simp [graftMeet]
  idem := fun _ a => graft_id p X a
  comm := by
    intro x y a b
    unfold graftMeet
    split
    · rw [if_pos (by omega),X.comm _ _ (by omega) (by omega)]
    · split <;> split <;> try split
      all_goals omega
  below := by
    intro x y a b
    unfold graftMeet
    split
    · have := X.below (x-(p+1)) (y-(p+1)) (by omega) (by omega)
      omega
    · split <;> omega
  assoc := fun _ _ _ a b c => graft_assoc p X a b c
  chain := by
    intro x y u a b c hx hy
    by_cases e : p < x ∧ p < y ∧ p < u
    · obtain ⟨l,m,n⟩ := e
      rw [graftMeet,if_pos ⟨l,n⟩] at hx
      rw [graftMeet,if_pos ⟨m,n⟩] at hy
      rw [graftMeet,if_pos ⟨l,m⟩]
      have := X.chain (x-(p+1)) (y-(p+1)) (u-(p+1))
        (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
    · unfold graftMeet at *
      split at hx <;> split at hy <;> try split at hx <;> try split at hy
      all_goals repeat' first | omega | split | split at hx | split at hy

variable {p X} {z : Colour} {Y : Tree}

@[simp] theorem graft_n (p X z) : (graft p X z).n = X.n+(p+1) := rfl

theorem graft_col (p X z i) : (graft p X z).col (i+(p+1)) = X.col i := by
  simp [graft, show p < i+(p+1) by omega]

theorem graft_meet (p X z i j) :
    (graft p X z).meet (i+(p+1)) (j+(p+1)) = X.meet i j + (p+1) := by
  simp [graft,graftMeet,show p < i+(p+1) by omega,show p < j+(p+1) by omega]

theorem graft_pure (p) (h : Pure z X) : Pure z (graft p X z) := by
  intro i hi
  rw [graft_n] at hi
  change (if p < i then X.col (i-(p+1)) else z) = z
  split
  · exact h _ (by omega)
  · rfl

theorem base_graft (X p z) : X ≼ graft p X z :=
  ⟨fun i => i+(p+1),fun _ hi => Nat.add_le_add_right hi _,
    fun _ _ _ _ e => Nat.add_right_cancel e,fun i _ => graft_col p X z i,
    fun i j _ _ => graft_meet p X z i j⟩

end Tree3

-- Tree3.Decoration
namespace Tree3
variable {X Y : Tree} {z t : Colour} {p q : Nat}

/-- Restrict an embedding whose image misses the new root and its new leaves. -/
theorem descend (f : Nat → Nat)
    (b : ∀ i, i ≤ X.n → f i ≤ Y.n+(q+1))
    (low : ∀ i, i ≤ X.n → q < f i)
    (inj : ∀ i j, i ≤ X.n → j ≤ X.n → f i = f j → i = j)
    (c : ∀ i, i ≤ X.n → (graft q Y t).col (f i) = X.col i)
    (m : ∀ i j, i ≤ X.n → j ≤ X.n →
      (graft q Y t).meet (f i) (f j) = f (X.meet i j)) :
    X ≼ Y := by
  refine ⟨fun i => f i - (q+1),?_,?_,?_,?_⟩
  · intro i a; dsimp only; have := b _ a; omega
  · intro i j a d e
    dsimp only at e
    have := low i a
    have := low j d
    apply inj i j a d; omega
  · intro i a
    have e := c i a
    change (if q < f i then Y.col (f i - (q+1)) else t) = X.col i at e
    rwa [if_pos (low i a)] at e
  · intro i j a d
    have e := m i j a d
    change graftMeet q Y (f i) (f j) = _ at e
    rw [graftMeet,if_pos ⟨low i a,low j d⟩] at e
    dsimp only; omega

theorem respect {f : Nat → Nat}
    (b : ∀ i, i ≤ X.n → f i ≤ Y.n)
    (inj : ∀ i j, i ≤ X.n → j ≤ X.n → f i = f j → i = j)
    (m : ∀ i j, i ≤ X.n → j ≤ X.n → Y.meet (f i) (f j) = f (X.meet i j))
    {i j} (hi : i ≤ X.n) (hj : j ≤ X.n) (neq : i ≠ j) (h : X.meet i j = i) :
    f i < f j := by
  have l := Y.below _ _ (b j hj) (b i hi)
  rw [Y.comm _ _ (b j hj) (b i hi),m i j hi hj,h] at l
  have : f i ≠ f j := fun e => neq (inj i j hi hj e)
  omega

theorem peel (e : graft p X z ≼ graft q Y t) (nonempty : 0 < X.n ∨ q = 0) :
    X ≼ Y := by
  obtain ⟨f,b,inj,c,m⟩ := e
  let a := p+1
  have hi : ∀ i, i ≤ X.n → i+a ≤ (graft p X z).n :=
    fun i h => Nat.add_le_add_right h _
  have top : 0 < f (0+a) := by
    have h := respect b inj m (Nat.zero_le _) (hi 0 (Nat.zero_le _))
      (by unfold a; omega) ((graft p X z).root _ (hi 0 (Nat.zero_le _)))
    omega
  have bot : q < f (0+a) := by
    rcases nonempty with hx|hq
    · have u := hi 0 (Nat.zero_le _)
      have v := hi 1 hx
      have ne : f (0+a) ≠ f (1+a) :=
        fun e => (by omega : 0+a ≠ 1+a) (inj _ _ u v e)
      have r := m _ _ u v
      rw [graft_meet, X.root 1 hx] at r
      change graftMeet q Y (f (0+a)) (f (1+a)) = f (0+a) at r
      rw [graftMeet] at r
      split at r
      · omega
      · omega
    · omega
  apply descend (X:=X) (Y:=Y) (t:=t) (q:=q) (fun i => f (i+a))
  · exact fun i h => b _ (hi i h)
  · intro i h
    have l := (graft q Y t).below _ _ (b _ (hi i h)) (b _ (hi 0 (Nat.zero_le _)))
    rw [(graft q Y t).comm _ _ (b _ (hi i h)) (b _ (hi 0 (Nat.zero_le _))),
      m _ _ (hi 0 (Nat.zero_le _)) (hi i h),graft_meet,X.root i h] at l
    unfold a at *
    omega
  · intro i j u v e
    exact Nat.add_right_cancel (inj _ _ (hi i u) (hi j v) e)
  · intro i h
    exact (c _ (hi i h)).trans (graft_col _ _ _ _)
  · intro i j u v
    have r := m _ _ (hi i u) (hi j v)
    rw [graft_meet] at r
    exact r

def stem (z : Colour) : Nat → Tree → Tree
  | 0, X => X
  | n+1, X => graft 0 (stem z n X) z

@[simp] theorem stem_n (z h X) : (stem z h X).n = X.n+h := by
  induction h with
  | zero => simp [stem]
  | succ h ih => simp [stem,ih,Nat.add_assoc]

theorem stem_pure (h) (p : Pure z X) : Pure z (stem z h X) := by
  induction h with
  | zero => exact p
  | succ _ ih => exact graft_pure _ ih

theorem stem_reflect {h} (e : stem z h X ≼ stem t h Y) : X ≼ Y := by
  induction h with
  | zero => exact e
  | succ h ih => exact ih (peel e (Or.inr rfl))

theorem base_stem (X z h) : X ≼ stem z h X := by
  induction h with
  | zero => exact Emb.refl X
  | succ _ ih => exact ih.trans (base_graft _ _ _)

theorem fork_pass (e : graft 1 X z ≼ graft 0 Y t) : graft 1 X z ≼ Y := by
  obtain ⟨f,b,inj,c,m⟩ := e
  let A := graft 1 X z
  have u : 1 ≤ (graft 1 X z).n := by simp
  have v : 2 ≤ (graft 1 X z).n := by simp
  have u1 := respect b inj m (Nat.zero_le _) u (by omega) (A.root _ u)
  have v1 := respect b inj m (Nat.zero_le _) v (by omega) (A.root _ v)
  have a := m 1 2 u v
  change graftMeet 0 Y (f 1) (f 2) = f 0 at a
  rw [graftMeet,if_pos (by omega)] at a
  have pos : 0 < f 0 := by omega
  refine descend (q:=0) (t:=t) f b ?_ inj c m
  intro i hi
  have d := (graft 0 Y t).below _ _ (b i hi) (b _ (Nat.zero_le _))
  rw [(graft 0 Y t).comm _ _ (b i hi) (b _ (Nat.zero_le _)),
    m _ _ (Nat.zero_le _) hi, A.root _ hi] at d
  omega

theorem fork_stem {n} (e : graft 1 X z ≼ stem t n Y) : graft 1 X z ≼ Y := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih (fork_pass e)

/-- A smaller variant gadget than the one in the paper. Its size varies
with the index. A fork forces a match below any added unary parents. -/
def decorate (z : Colour) (h : Nat) (X : Tree) := stem z h (graft 1 X z)

@[simp] theorem decorate_n (z h X) : (decorate z h X).n = X.n+2+h := by
  simp [decorate]

theorem decorate_pure (h) (p : Pure z X) : Pure z (decorate z h X) :=
  stem_pure _ (graft_pure _ p)

theorem decorate_reflect {h l} (p : Pure z X) (q : Pure z Y)
    (e : decorate z h X ≼ decorate z l Y) : X ≼ Y := by
  have a : graft 1 X z ≼ graft 1 Y z :=
    fork_stem (n:=l) ((base_stem _ z h).trans e)
  by_cases b : 0 < X.n
  · exact peel a (Or.inl b)
  · exact (single_iff (by omega : X.n = 0)).2
      ⟨0, Nat.zero_le _,(p 0 (Nat.zero_le _)).trans (q 0 (Nat.zero_le _)).symm⟩
end Tree3

-- Tree3.Dense
namespace Tree3

def Supply (z : Colour) (m : Nat) : Prop :=
  ∃ u : Seq, Good u m ∧ ∀ i, i < m → ¬ Pure z (u i)

variable {s : Seq} {N t a m : Nat} {z : Colour}

theorem finish (h : Longest s N) (su : Supply z m) {l : Nat} (u : Seq)
    (pureAll : ∀ i, i < l → Pure z (u i))
    (sz : ∀ i, i < l → (u i).n ≤ m+i)
    (bad : ∀ i j, i < j → j < l → ¬ u i ≼ u j) :
    m + l ≤ N := by
  obtain ⟨v,g,nop⟩ := su
  exact h.2 _ _ (g.append sz bad (fun i j hi hj e => nop i hi ((pureAll j hj).pull e)))

/-- The only properties required of the first (marker) representation. -/
structure Encoder (s : Seq) (N t : Nat) (z : Colour) (a : Nat) where
  F : Tree → Tree
  colour : ∀ i, t ≤ i → i < N → Pure z (F (s i))
  size : ∀ i, t ≤ i → i < N → (F (s i)).n + 1 ≤ a*((s i).n + 1)
  reflect : ∀ i j, t ≤ i → i < j → j < N → F (s i) ≼ F (s j) → s i ≼ s j

theorem dense_control (h : Longest s N) (su : Supply z m)
    (pos : 0 < a) (room : a*(t+2)+2 ≤ m) (enc : Encoder s N t z a) :
    False := by
  let i := fun q => t + q/a
  let H := fun q => a - q%a
  let v := fun q => decorate z (H q) (enc.F (s (i q)))
  let L := (N-t)*a
  have hi : ∀ q, q < L → i q < N := by
    intro q b
    have d := (Nat.div_lt_iff_lt_mul pos).2 b
    have qpos := Nat.zero_le (q/a)
    unfold i
    omega
  have ge : ∀ q, t ≤ i q := fun q => Nat.le_add_right _ _
  have col : ∀ q, q < L → Pure z (enc.F (s (i q))) :=
    fun q b => enc.colour _ (ge q) (hi q b)
  have pureAll : ∀ q, q < L → Pure z (v q) := fun q b => decorate_pure _ (col q b)
  have sz : ∀ q, q < L → (v q).n ≤ m+q := by
    intro q b
    have e := enc.size _ (ge q) (hi q b)
    have c := Nat.mul_le_mul_left a (Nat.succ_le_succ (h.1.bound _ (hi q b)))
    have modq := Nat.div_add_mod q a
    have bound : a*(i q+1) = a*t + a*(q/a) + a := by
      unfold i; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    change a*((s (i q)).n + 1) ≤ a*(i q+1) at c
    rw [bound] at c
    have suble := Nat.sub_le a (q%a)
    rw [Nat.mul_add,Nat.mul_two] at room
    unfold v H
    rw [decorate_n]
    omega
  have bad : ∀ x y, x < y → y < L → ¬ v x ≼ v y := by
    intro x y xy yl emb
    have xl : x < L := by omega
    have dx := Nat.div_add_mod x a
    have dy := Nat.div_add_mod y a
    have mx := Nat.mod_lt x pos
    have my := Nat.mod_lt y pos
    have ord : x/a ≤ y/a := by
      apply Nat.le_of_not_lt
      intro e
      have := Nat.mul_le_mul_left a e
      rw [Nat.mul_succ] at this
      omega
    by_cases eq : x/a = y/a
    · have b := emb.size
      unfold v H i at b
      rw [decorate_n,decorate_n,eq] at b
      rw [eq] at dx
      omega
    · have ij : i x < i y := by unfold i; omega
      exact h.1.bad _ _ ij (hi y yl) (enc.reflect _ _ (ge x) ij (hi y yl)
        (decorate_reflect (col x xl) (col y yl) emb))
  have len := finish h su v pureAll sz bad
  have l1 := Nat.le_mul_of_pos_right (N-t) pos
  have l2 := Nat.le_mul_of_pos_left (t+2) pos
  unfold L at len
  omega

theorem density_arith (b : 3 ≤ t) : (4*t^3)*(t+2)+2 ≤ t-1+t^7 := by
  have v : 27 ≤ t^3 := Nat.pow_le_pow_left b 3
  have c : 27*t ≤ t^4 := by
    rw [show 4 = 3+1 from rfl,Nat.pow_succ]
    exact Nat.mul_le_mul_right _ v
  have d : 4*(t+2)+2 ≤ t^4 := by omega
  have j := Nat.mul_le_mul_left (t^3) d
  rw [Nat.mul_add,Nat.mul_two,← Nat.pow_add] at j
  change t^3 * (4 * (t+2)) + (t^3+t^3) ≤ t^7 at j
  rw [Nat.mul_comm 4, Nat.mul_assoc]
  omega

theorem dense_impossible (h : Longest s N) (ht : 3 ≤ t)
    (su : Supply z m) (room : t-1+t^7 ≤ m) (enc : Encoder s N t z (4*t^3)) :
    False := by
  have v : 27 ≤ t^3 := Nat.pow_le_pow_left ht 3
  exact dense_control h su (by omega) (Nat.le_trans (density_arith ht) room) enc

end Tree3

-- Tree3.Mixed
namespace Tree3
variable {s : Seq} {N k : Nat} {r : Shape}

structure Mixed (s : Seq) (N k : Nat) (r : Shape) : Prop where
  longest : Longest s N
  positive : 0 < k
  peak : r.Peak s N k
  clean : ∀ i, ¬ r.Exception s k N i
  diff : r.root ≠ r.leaf

namespace Mixed
variable (m : Mixed s N k r)
include m

theorem peak_info : k < N ∧ r.tree k ≼ s k ∧ s k ≼ r.tree k ∧ Free s k (r.tree k) :=
  r.at_peak m.longest m.positive m.peak

theorem length : N = 2*k+2 := by
  have d : r.delta = 1 := if_neg m.diff
  have := r.exact_length m.longest m.positive m.peak m.clean
  omega

theorem at_end (i : Nat) (ki : k ≤ i) (in' : i < N) : s i ≼ r.tree k :=
  Classical.byContradiction (fun h => m.clean i ⟨ki,in',h⟩)

theorem pure_before_peak {i : Nat} {z : Colour} 
    (hz : z = r.root ∨ z = r.leaf) (pz : Pure z (s i)) : 0 < (s i).n ∧ i < k ∨ k ≤ i := by
  by_cases l : k ≤ i
  · exact Or.inr l
  left
  refine ⟨?_,by omega⟩
  apply Nat.lt_of_not_le
  intro no
  apply m.peak_info.2.2.2 i (by omega)
  apply (single_iff (Nat.eq_zero_of_le_zero no)).2
  rcases hz with a|a
  · exact ⟨0,Nat.zero_le _,(pz _ (Nat.zero_le _)).trans a⟩
  · exact ⟨1,m.positive,(pz _ (Nat.zero_le _)).trans a⟩

theorem forbidden_pair (z : Colour) : ¬(Shape.mk true z z (fun _ => rfl)).tree 1 ≼ r.tree k := by
  let a := (Shape.mk true z z (fun _ => rfl)).tree 1
  intro e
  rcases r.classify e with x|x
  · have h : z = r.root := x.1 0 (Nat.zero_le _)
    have g : z = r.leaf := x.1 1 (Nat.le_refl _)
    exact m.diff (h.symm.trans g)
  · have h : 1 = 0 := x.2.1
    omega

theorem not_first (z) (hz : z = r.root ∨ z = r.leaf) : (s 0).col 0 ≠ z := by
  intro hz0
  apply m.peak_info.2.2.2 0 m.positive
  have bound := m.longest.1.bound 0 (Nat.lt_trans m.positive m.peak_info.1)
  apply (single_iff (Nat.eq_zero_of_le_zero bound)).2
  rcases hz with a|a
  · exact ⟨0,Nat.zero_le _,hz0.trans a⟩
  · exact ⟨1,m.positive,hz0.trans a⟩

theorem pair_before (z) (hz : z = r.root ∨ z = r.leaf) :
    ∃ i, i < k ∧ Pure z (s i) := by
  let A := (Shape.mk true z z (fun _ => rfl)).tree 1
  have pureA : Pure z A := by
    intro j _
    simp [A,Shape.tree,Shape.colour]
  have free : Free s 1 A := by
    intro j hj e
    obtain rfl : j = 0 := by omega
    exact m.not_first z hz (pureA.pull e 0 (Nat.zero_le _))
  have oneN := Nat.lt_trans m.positive m.peak_info.1
  obtain ⟨i,_,hi,a,b⟩ := m.longest.saturated (i:=1) (X:=A)
    (by omega) (Nat.le_refl _) free
  exact ⟨i,Nat.lt_of_not_le (fun l => m.forbidden_pair z
    (a.trans (m.at_end _ l hi))),pureA.pull b⟩

theorem earliest (z) (hz : z = r.root ∨ z = r.leaf) :
    ∃ i, 1 ≤ i ∧ i < k ∧ Pure z (s i) ∧ ∀ j, j < i → ¬ Pure z (s j) := by
  obtain ⟨i,a,b⟩ := m.pair_before z hz
  let P := fun d => ∃ j, j+d = k ∧ Pure z (s j)
  obtain ⟨d,_,⟨j,f,g⟩,maximal⟩ :=
    largest (P:=P) (n:=k) ⟨k-i,by omega,i,by omega,b⟩
  have pos : j ≠ 0 := by
    intro e; subst j
    exact m.not_first z hz (g 0 (Nat.zero_le _))
  have big := maximal (k-i) (by omega) ⟨i,by omega,b⟩
  refine ⟨j,by omega,by omega,g,?_⟩
  intro h hj pureH
  have := maximal (k-h) (by omega) ⟨h,by omega,pureH⟩
  omega

end Mixed

/-- t is the one-based position of the later of the two first pure terms. -/
structure Start (s : Seq) (k : Nat) (r : Shape) (z : Colour) (t : Nat) : Prop where
  three : 3 ≤ t
  inside : t ≤ k
  used : z = r.root ∨ z = r.leaf
  other : ∀ u, (u = r.root ∨ u = r.leaf) → ∃ j, j < t ∧ Pure u (s j)
  anchor : Pure z (s (t-1))
  fresh : ∀ i, i < t-1 → ¬ Pure z (s i)

theorem Mixed.start (m : Mixed s N k r) : ∃ z t, Start s k r z t := by
  obtain ⟨i,a,b,c,d⟩ := m.earliest r.root (Or.inl rfl)
  obtain ⟨j,e,f,g,h⟩ := m.earliest r.leaf (Or.inr rfl)
  have neq : i ≠ j := by
    intro l; subst j
    exact m.diff ((c 0 (Nat.zero_le _)).symm.trans (g 0 (Nat.zero_le _)))
  by_cases l : i < j
  · refine ⟨r.leaf,j+1,by omega,by omega,Or.inr rfl,?_,g,h⟩
    rintro u (rfl|rfl)
    · exact ⟨i,by omega,c⟩
    · exact ⟨j,by omega,g⟩
  · refine ⟨r.root,i+1,by omega,by omega,Or.inl rfl,?_,c,d⟩
    rintro u (rfl|rfl)
    · exact ⟨i,by omega,c⟩
    · exact ⟨j,by omega,g⟩

end Tree3

-- Tree3.Front
namespace Tree3
namespace Mixed
variable {s : Seq} {N k t : Nat} {r : Shape} {z : Colour}

def Off (s : Seq) (t k : Nat) (z : Colour) (i : Nat) :=
  t ≤ i ∧ i < k ∧ ¬ Pure z (s i)
def On (s : Seq) (t k : Nat) (z : Colour) (i : Nat) :=
  t ≤ i ∧ i < k ∧ Pure z (s i)

theorem count_middle (c : Start s k r z t) :
    count k (On s t k z) + count k (Off s t k z) = k-t := by
  have le := c.inside
  have spl := count_split k (fun i => t ≤ i) (fun i => Pure z (s i))
  rw [count_suffix le] at spl
  have a : count k (On s t k z) = count k (fun i => t ≤ i ∧ Pure z (s i)) :=
    Nat.le_antisymm (count_mono (fun _ _ u => ⟨u.1,u.2.2⟩))
      (count_mono (fun _ hi u => ⟨u.1,hi,u.2⟩))
  have b : count k (Off s t k z) = count k (fun i => t ≤ i ∧ ¬ Pure z (s i)) :=
    Nat.le_antisymm (count_mono (fun _ _ u => ⟨u.1,u.2.2⟩))
      (count_mono (fun _ hi u => ⟨u.1,hi,u.2⟩))
  omega

theorem free_before (m : Mixed s N k r) {i : Nat} (ik : i < k) (j) :
    ¬ s i ≼ r.tree j := by
  intro e
  have sz := m.longest.1.bound i (Nat.lt_trans ik m.peak_info.1)
  exact m.peak_info.2.2.2 i ik (r.shrink m.positive e (by omega))

theorem impure (m : Mixed s N k r) {l} (p : 0 < l) : ¬ Pure z (r.tree l) := by
  intro pureL
  have e : r.root = z := pureL 0 (Nat.zero_le _)
  have f : r.leaf = z := pureL 1 p
  exact m.diff (e.trans f.symm)

/-- First schedule the affordable non-pure terms before k, then the mixed
stars of all sizes down to two vertices. No pure z tree was used. -/
theorem front (m : Mixed s N k r) (c : Start s k r z t)
    (P : Nat → Prop)
    (select : ∀ i, i < k → P i → Off s t k z i ∧ (s i).n ≤ t-1) :
    Supply z (2*(t-1+count k P)) := by
  let a := t-1
  let b := a+count k P
  let u := fun i => s (atIdx k P i)
  let v := splice s a u
  let w := r.tail b
  have ht := c.three
  have tk := c.inside
  have kn := m.peak_info.1
  have spec := fun i (h : i < count k P) => select _ (idx_spec h).1 (idx_spec h).2
  have g : Good v b := by
    apply (m.longest.1.cut (show a ≤ N by unfold a; omega)).append
    · intro j hj
      exact Nat.le_trans (spec j hj).2 (Nat.le_add_right _ _)
    · intro i j ij hj
      exact m.longest.1.bad _ _ (idx_strict ij hj) (Nat.lt_trans (idx_spec hj).1 kn)
    · intro i j hi hj
      have := (spec j hj).1.1
      exact m.longest.1.bad _ _ (show i < atIdx k P j by unfold a at hi; omega)
        (Nat.lt_trans (idx_spec hj).1 kn)
  have f : ∀ i, i < b → ¬Pure z (v i) ∧ ∀ j, ¬ v i ≼ r.tree j := by
    intro i hi
    unfold v splice
    split
    · rename_i lt
      exact ⟨c.fresh _ lt,m.free_before (by unfold a at lt; omega)⟩
    · have h' : i-a < count k P := by unfold b at hi; omega
      exact ⟨(spec _ h').1.2.2,m.free_before (idx_spec h').1⟩
  have ww : ∀ j, j < b → w j = r.tree (b-j) := by
    intro j jh
    exact if_pos (Nat.le_of_lt jh)
  change Supply z (2*b)
  rw [Nat.two_mul]
  refine ⟨splice v b w, g.append ?_ ?_ ?_,?_⟩
  · intro j hj; rw [ww _ hj,r.size]; omega
  · intro i j ij hj; exact r.tail_bad ij (by omega)
  · intro i j hi hj; rw [ww _ hj]; exact (f _ hi).2 _
  · intro i hi
    unfold splice
    split
    · exact (f _ (by omega)).1
    · rw [ww _ (by omega)]
      exact m.impure (by omega)

def flat (z : Colour) : Shape := ⟨false,z,z,fun _ => rfl⟩

/-- One added parent and two distinct vertices below it exclude every star. -/
theorem not_flat {X : Tree} (h : 0 < X.n) (j) : ¬ graft 0 X z ≼ (flat z).tree j := by
  intro e
  rcases (flat z).classify e with fit | ex
  · have y := fit.2 1 2 (by simp) (by simp; omega)
    change (graft 0 X z).meet (0+(0+1)) (1+(0+1)) = 0 at y
    rw [graft_meet] at y
    omega
  · exact ex.1 rfl

theorem pure_tail_gain (m : Mixed s N k r) (c : Start s k r z t)
    {b : Nat} (su : Supply z b) (gain : k < b + count k (On s t k z)) : False := by
  let P := On s t k z
  let n := count k P
  let f := atIdx k P
  let u := fun j => graft 0 (s (f j)) z
  have kn := m.peak_info.1
  have ht := c.three
  have spec : ∀ j, j < n → On s t k z (f j) := fun _ a => (idx_spec a).2
  have skip : ∀ j, j < n → f j + (n-j) ≤ k := by
    intro j hj
    let l := n-j
    have cnt : l ≤ k-f j := by
      apply pigeon (fun i => f (j+i) - f j)
      · intro i hi
        have hji : j+i < count k P := by change j+i < n; unfold l at hi; omega
        have lo : f j ≤ f (j+i) := by
          by_cases x : i = 0
          · subst i; exact Nat.le_refl _
          · exact Nat.le_of_lt (idx_strict (by omega) hji)
        have y := (spec _ hji).2.1
        omega
      · intro x y hx hy he
        unfold l at hx hy
        have lox : f j ≤ f (j+x) := by
          by_cases e : x = 0
          · subst x; exact Nat.le_refl _
          · exact Nat.le_of_lt (idx_strict (by omega) (show j+x < count k P by change j+x < n; omega))
        have loy : f j ≤ f (j+y) := by
          by_cases e : y = 0
          · subst y; exact Nat.le_refl _
          · exact Nat.le_of_lt (idx_strict (by omega) (show j+y < count k P by change j+y < n; omega))
        have e : f (j+x) = f (j+y) := by omega
        have := idx_inj (show j+x < count k P by change j+x < n; omega)
          (show j+y < count k P by change j+y < n; omega) e
        omega
    have y := (spec j hj).2.1
    unfold l at cnt; omega
  change k < b+n at gain
  obtain ⟨v,g,hv⟩ := su
  have good : Good (splice v b u) (b+n) := by
    apply g.append
    · intro j hj
      have a := m.longest.1.bound _ (Nat.lt_trans (spec _ hj).2.1 kn)
      have d := skip j hj
      unfold u
      rw [graft_n]
      omega
    · intro i j ij hj e
      exact m.longest.1.bad _ _ (idx_strict (P:=P) (n:=k) ij hj)
        (Nat.lt_trans (spec j hj).2.1 kn) (peel e (Or.inr rfl))
    · intro i j hi hj e
      exact hv i hi ((graft_pure 0 (spec _ hj).2.2).pull e)
  have free : Free (splice v b u) (b+n) ((flat z).tree (b+n)) := by
    intro i hi e
    unfold splice at e
    split at e
    · have pureF : Pure z ((flat z).tree (b+n)) := by
        intro j _; simp [flat,Shape.tree,Shape.colour]
      exact hv i (by omega) (pureF.pull e)
    · have a := spec (i-b) (by omega)
      have pos := ((m.pure_before_peak c.used a.2.2).resolve_right (Nat.not_le_of_lt a.2.1)).1
      exact not_flat pos _ e
  have big := m.longest.2 _ _ ((flat z).complete (by omega) good free)
  have := m.length
  omega

theorem some_large (m : Mixed s N k r) (c : Start s k r z t) :
    ∃ i, Off s t k z i ∧ t ≤ (s i).n := by
  apply Classical.byContradiction
  intro no
  have a := m.front c (Off s t k z) (fun i _ h =>
    ⟨h, Nat.le_sub_one_of_lt (Nat.lt_of_not_le (fun b => no ⟨i,h,b⟩))⟩)
  have e := count_middle c
  have b := c.three
  have d := c.inside
  exact m.pure_tail_gain c a (by omega)
end Mixed
end Tree3

-- Tree3.Induced
namespace Tree3
open Classical
variable {X : Tree} {P : Nat → Prop}

structure Closed (X : Tree) (P : Nat → Prop) : Prop where
  zero : P 0
  inside : ∀ i, P i → i ≤ X.n
  meet : ∀ i j, P i → P j → P (X.meet i j)

abbrev Tree.total (X : Tree) := X.n+1
noncomputable def card (X : Tree) (P : Nat → Prop) := count X.total P

theorem first_witness {P : Nat → Prop} {n} (ex : ∃ i, i ≤ n ∧ P i) :
    ∃ i, i ≤ n ∧ P i ∧ ∀ j, j < i → ¬ P j := by
  obtain ⟨i,b,h⟩ := ex
  let Q := fun d => ∃ j, j+d=n ∧ P j
  obtain ⟨d,_,⟨j,a,f⟩,mx⟩ :=
    largest (P:=Q) (n:=n) ⟨n-i,by omega,i,by omega,h⟩
  refine ⟨j,by omega,f,?_⟩
  intro l jl t
  have := mx (n-l) (by omega) ⟨l,by omega,t⟩
  omega

theorem closed_step (c : Closed X P) (h : card X P < X.total) :
    ∃ Q, Closed X Q ∧ (∀ i, P i → Q i) ∧ card X Q = card X P + 1 := by
  have ex : ∃ i, i ≤ X.n ∧ ¬P i := by
    apply byContradiction
    intro no
    have all : count X.total (fun _ => True) ≤ count X.total P :=
      count_mono (fun i hi _ => byContradiction (fun u => no ⟨i,Nat.le_of_lt_succ hi,u⟩))
    rw [count_all] at all
    exact Nat.not_le_of_lt h all
  obtain ⟨x,b,bad,small⟩ := first_witness ex
  let Q := fun i => P i ∨ i=x
  have below : ∀ i, i ≤ x → Q i := by
    intro i le
    by_cases e : i=x
    · exact Or.inr e
    · exact Or.inl (byContradiction (small i (by omega)))
  have inner : ∀ i, Q i → i ≤ X.n := by
    rintro i (a|a)
    · exact c.inside _ a
    · omega
  have qc : Closed X Q := by
    refine ⟨Or.inl c.zero,inner,?_⟩
    rintro i j (a|a) (d|d)
    · exact Or.inl (c.meet _ _ a d)
    · subst j
      rw [X.comm _ _ (c.inside _ a) b]
      exact below _ (X.below _ _ b (c.inside _ a))
    · subst i; exact below _ (X.below _ _ b (c.inside _ d))
    · subst i; subst j; rw [X.idem _ b]; exact Or.inr rfl
  refine ⟨Q,qc,fun i p => Or.inl p,?_⟩
  have s := count_split X.total Q P
  have eq : count X.total (fun i => Q i ∧ P i) = count X.total P :=
    Nat.le_antisymm (count_mono (fun _ _ a => a.2))
      (count_mono (fun _ _ a => ⟨Or.inl a,a⟩))
  let A := fun i => Q i ∧ ¬P i
  have lm : count X.total A ≤ 1 := by
    apply count_out 1 (fun _ => 0) (fun _ _ _ => Nat.zero_lt_succ _)
    exact fun _ _ _ _ u v _ => (u.1.resolve_left u.2).trans (v.1.resolve_left v.2).symm
  have lg : 0 < count X.total A := count_pos (Nat.lt_succ_of_le b) ⟨Or.inr rfl,bad⟩
  unfold card A at *
  omega

theorem closed_grow (c : Closed X P) {m} (a : card X P ≤ m) (b : m ≤ X.total) :
    ∃ Q, Closed X Q ∧ (∀ i, P i → Q i) ∧ card X Q = m := by
  obtain ⟨j,rfl⟩ := Nat.le.dest a
  induction j with
  | zero => exact ⟨P,c,fun _ q => q,rfl⟩
  | succ j ih =>
    obtain ⟨Q,d,e,f⟩ := ih (by omega) (by omega)
    obtain ⟨R,u,v,w⟩ := closed_step d (by omega)
    exact ⟨R,u, fun i q => v _ (e _ q), by omega⟩

/-- Reindex a meet-closed subset in increasing order. -/
theorem induce (c : Closed X P) {l} (num : card X P = l+1) :
    ∃ Y : Tree, Y.n = l ∧ Y ≼ X ∧
    ∃ f : Nat → Nat, f 0 = 0 ∧ (∀ x, P x → f x ≤ l) ∧
      (∀ i j, P i → P j → f i = f j → i = j) ∧
      (∀ i, P i → Y.col (f i) = X.col i) ∧
      ∀ i j, P i → P j → Y.meet (f i) (f j) = f (X.meet i j) := by
  unfold card at num
  let u := atIdx X.total P
  have inU : ∀ i, i ≤ l → P (u i) :=
    fun i hi => (idx_spec (P:=P) (n:=X.total) (i:=i) (by omega)).2
  have ub := fun i hi => c.inside _ (inU i hi)
  have chooseIdx : ∀ x, ∃ i, P x → i ≤ l ∧ u i = x := by
    intro x
    by_cases h : P x
    · obtain ⟨i,b,e⟩ := idx_onto (n:=X.total) (Nat.lt_succ_of_le (c.inside _ h)) h
      exact ⟨i,fun _ => ⟨by omega,e⟩⟩
    · exact ⟨0,fun t => False.elim (h t)⟩
  let f := fun x => choose (chooseIdx x)
  have fb : ∀ i, P i → f i ≤ l := fun i h => (choose_spec (chooseIdx i) h).1
  have inv : ∀ i, P i → u (f i) = i := fun i h => (choose_spec (chooseIdx i) h).2
  have ui : ∀ i j, i ≤ l → j ≤ l → u i = u j → i = j :=
    fun i j a b => idx_inj (n:=X.total) (P:=P) (by omega) (by omega)
  have fi : ∀ i j, P i → P j → f i = f j → i = j := by
    intro i j a b e
    exact (inv _ a).symm.trans ((congrArg u e).trans (inv _ b))
  have um : ∀ i j, i ≤ l → j ≤ l → u i ≤ u j → i ≤ j := by
    intro i j _ _ h
    apply Nat.le_of_not_lt
    intro e
    exact Nat.not_lt_of_ge h (idx_strict (P:=P) (n:=X.total) e (by omega))
  have fz := Nat.eq_zero_of_le_zero
    (um (f 0) 0 (fb _ c.zero) (Nat.zero_le _) (by rw [inv 0 c.zero]; omega))
  have uz : u 0 = 0 := by simpa [fz] using inv 0 c.zero
  let M := fun i j => f (X.meet (u i) (u j))
  have mb := fun i j a b => fb _ (c.meet _ _ (inU i a) (inU j b))
  have mm : ∀ i j, i ≤ l → j ≤ l → u (M i j) = X.meet (u i) (u j) :=
    fun i j a b => inv _ (c.meet _ _ (inU i a) (inU j b))
  let Y : Tree := {
    n := l
    col := fun i => X.col (u i)
    meet := M
    root := by
      intro i a; unfold M; rw [uz,X.root _ (ub i a),fz]
    idem := by
      intro i a; apply ui _ _ (mb i i a a) a; rw [mm i i a a,X.idem _ (ub i a)]
    comm := by
      intro i j a b; unfold M; rw [X.comm _ _ (ub i a) (ub j b)]
    below := by
      intro i j a b; apply um _ _ (mb i j a b) a
      rw [mm i j a b]; exact X.below _ _ (ub i a) (ub j b)
    assoc := by
      intro i j v a b d
      change f (X.meet (u (M i j)) (u v)) = f (X.meet (u i) (u (M j v)))
      rw [mm i j a b,mm j v b d,X.assoc _ _ _ (ub i a) (ub j b) (ub v d)]
    chain := by
      intro i j v a b d e g
      have e' := mm i v a d
      have g' := mm j v b d
      rw [e] at e'
      rw [g] at g'
      rcases X.chain _ _ _ (ub i a) (ub j b) (ub v d) e'.symm g'.symm with x|x
      · exact Or.inl (ui _ _ (mb _ _ a b) a ((mm _ _ a b).trans x))
      · exact Or.inr (ui _ _ (mb _ _ a b) b ((mm _ _ a b).trans x)) }
  refine ⟨Y,rfl,⟨u,ub,ui,fun _ _ => rfl,fun i j a b => (mm i j a b).symm⟩,
    f,fz,fb,fi,?_,?_⟩
  · intro i a; exact congrArg X.col (inv i a)
  · intro i j a b
    change f (X.meet (u (f i)) (u (f j))) = _
    rw [inv i a,inv j b]
end Tree3

-- Tree3.Seed
namespace Tree3
open Classical
variable {X : Tree} {P : Nat → Prop}

theorem count_one {n x} : count n (fun i => i = x) ≤ 1 := by
  apply count_out _ (fun _ => 0) (fun _ _ _ => Nat.zero_lt_succ _)
  intro i j _ _ a b _
  exact a.trans b.symm

theorem add_point (c : Closed X P) {x} (hx : x ≤ X.n) :
    ∃ Q, Closed X Q ∧ Q x ∧ (∀ i, P i → Q i) ∧ card X Q ≤ 2*card X P + 1 := by
  let R := fun v => ∃ i, P i ∧ X.meet x i = v
  let A := fun v => P v ∨ R v
  let Q := fun v => A v ∨ v = x
  have incl : ∀ i, P i → Q i := fun i a => Or.inl (Or.inl a)
  have ad : ∀ i, P i → Q (X.meet x i) := fun i a => Or.inl (Or.inr ⟨i,a,rfl⟩)
  have bound : ∀ v, Q v → v ≤ X.n := by
    rintro v ((p|⟨i,p,rfl⟩)|rfl)
    · exact c.inside _ p
    · exact X.bound hx (c.inside i p)
    · exact hx
  have onP : ∀ i j, P i → Q j → Q (X.meet i j) := by
    rintro i j a ((b|⟨v,b,rfl⟩)|rfl)
    · exact incl _ (c.meet _ _ a b)
    · rw [← X.assoc _ _ _ (c.inside _ a) hx (c.inside _ b),
          X.comm _ _ (c.inside _ a) hx,X.assoc _ _ _ hx (c.inside _ a) (c.inside _ b)]
      exact ad _ (c.meet _ _ a b)
    · rw [X.comm _ _ (c.inside _ a) hx]; exact ad _ a
  have onX : ∀ i, Q i → Q (X.meet x i) := by
    rintro i ((a|⟨v,b,rfl⟩)|rfl)
    · exact ad _ a
    · rw [← X.assoc _ _ _ hx hx (c.inside _ b),X.idem _ hx]; exact ad _ b
    · rw [X.idem _ hx]; exact Or.inr rfl
  have qc : Closed X Q := by
    refine ⟨incl _ c.zero,bound,?_⟩
    rintro i j ((a|⟨v,b,rfl⟩)|rfl) d
    · exact onP _ _ a d
    · rw [X.assoc _ _ _ hx (c.inside _ b) (bound _ d)]
      exact onX _ (onP _ _ b d)
    · exact onX _ d
  have sel : ∀ i, ∃ j, R i → P j ∧ X.meet x j = i := by
    intro i
    by_cases e : R i
    · obtain ⟨j,f,g⟩ := e; exact ⟨j,fun _ => ⟨f,g⟩⟩
    · exact ⟨0,fun t => False.elim (e t)⟩
  have a : card X R ≤ card X P := by
    apply count_in (fun i => choose (sel (atIdx X.total R i)))
    · intro i hi
      have z := (choose_spec (sel _) (idx_spec hi).2).1
      exact ⟨Nat.lt_succ_of_le (c.inside _ z),z⟩
    · intro i j hi hj eq
      have y := (choose_spec (sel _) (idx_spec hi).2).2
      have z := (choose_spec (sel _) (idx_spec hj).2).2
      rw [eq] at y
      exact idx_inj hi hj (y.symm.trans z)
  have b : card X A ≤ card X P + card X R := count_union (fun _ _ e => e)
  have d : card X Q ≤ card X A + count X.total (fun i => i=x) :=
    count_union (fun _ _ e => e)
  have e := count_one (n:=X.total) (x:=x)
  exact ⟨Q,qc,Or.inr rfl,incl,by omega⟩

theorem seed {x y v} (a : x ≤ X.n) (b : y ≤ X.n) (d : v ≤ X.n) :
    ∃ Q, Closed X Q ∧ Q x ∧ Q y ∧ Q v ∧ card X Q ≤ 15 := by
  have c : Closed X (fun i => i=0) :=
    ⟨rfl,fun _ e => e ▸ Nat.zero_le _,by
      intro i j hi hj; subst i; subst j; exact X.root 0 (Nat.zero_le _)⟩
  obtain ⟨R,hR,rx,_,cr⟩ := add_point c a
  obtain ⟨S,hS,sy,rs,cs⟩ := add_point hR b
  obtain ⟨Q,hQ,qv,sq,cq⟩ := add_point hS d
  have e : card X (fun i => i=0) ≤ 1 := count_one
  exact ⟨Q,hQ,sq _ (rs _ rx),sq _ sy,qv,by omega⟩

theorem bad_fit {r : Shape} (h : ¬ r.Fits X) :
    ∃ x y, x ≤ X.n ∧ y ≤ X.n ∧ (X.col x ≠ r.colour x ∨ X.meet x y ≠ r.joint x y) := by
  apply byContradiction
  intro no
  exact h ⟨fun x a => byContradiction (fun b => no ⟨x,x,a,a,Or.inl b⟩),
    fun x y a b => byContradiction (fun e => no ⟨x,y,a,b,Or.inr e⟩)⟩

theorem keep_witness {r : Shape} {z} (diff : r.root ≠ r.leaf)
    (bad : ¬ r.Fits X) (impure : ¬ Pure z X) {l} (lo : 14 ≤ l) (hi : l ≤ X.n) :
    ∃ Y, Y.n = l ∧ Y ≼ X ∧ ¬ r.Fits Y ∧ ¬ Pure z Y := by
  obtain ⟨x,y,a,b,fail⟩ := bad_fit bad
  have ex : ∃ v, v ≤ X.n ∧ X.col v ≠ z := by
    apply byContradiction
    intro no
    exact impure (fun i hi' => byContradiction (fun u => no ⟨i,hi',u⟩))
  obtain ⟨v,d,u⟩ := ex
  obtain ⟨P,c,px,py,pv,e⟩ := seed a b d
  obtain ⟨Q,cq,pq,eq⟩ := closed_grow c (m:=l+1) (by omega) (Nat.succ_le_succ hi)
  obtain ⟨Y,n,emb,f,fz,fb,fi,fc,fm⟩ := induce cq eq
  have qx := pq _ px
  have qy := pq _ py
  have qv := pq _ pv
  have ax := fb x qx
  have ay := fb y qy
  have av := fb v qv
  refine ⟨Y,n,emb,?_,fun p => u ((fc _ qv).symm.trans (p _ (by omega)))⟩
  intro fit
  rcases fail with col | meet
  · have e0 : f x = 0 ↔ x = 0 :=
      ⟨fun h => fi x 0 qx cq.zero (h.trans fz.symm),fun h => h ▸ fz⟩
    apply col
    rw [← fc x qx,fit.1 _ (by omega)]
    simp only [Shape.colour,e0]
  · by_cases e : x = y
    · subst y; exact meet (by simp [Shape.joint,X.idem x a])
    have line : ¬ r.line = true := fun h => diff (r.uniform h)
    have ne : f x ≠ f y := fun h => e (fi _ _ qx qy h)
    have out := fm _ _ qx qy
    rw [fit.2 _ _ (by omega) (by omega),Shape.joint,if_neg line,if_neg ne] at out
    apply meet
    rw [Shape.joint,if_neg line,if_neg e]
    exact fi _ _ (cq.meet _ _ qx qy) cq.zero (out.symm.trans fz.symm)
end Tree3

-- Tree3.Allowance
namespace Tree3
open Classical
namespace Mixed
variable {s : Seq} {N k t : Nat} {r : Shape} {z : Colour}

def Small (s : Seq) (t k : Nat) (z : Colour) (i : Nat) :=
  Off s t k z i ∧ (s i).n ≤ t-1

theorem many_sizes (m : Mixed s N k r) (c : Start s k r z t) {l}
    (hl : 14 ≤ l) (lt : l < t) :
    ∃ j, Small s t k z j ∧ (s j).n = l := by
  obtain ⟨i,off,large⟩ := m.some_large c
  have ik := off.2.1
  have nf : ¬ r.Fits (s i) := fun a =>
    m.free_before ik (s i).n (r.compare a (r.fits _) (Nat.le_refl _))
  obtain ⟨Y,n,e,notFit,notPure⟩ := keep_witness m.diff nf off.2.2 hl (by omega)
  obtain ⟨j,ij,jn,ys,sy⟩ := m.longest.subtreeAt (Nat.lt_trans ik m.peak_info.1) e
  have same : (s j).n = l := by have := ys.size; have := sy.size; omega
  have jk : j < k := by
    apply Nat.lt_of_not_le
    intro a
    rcases r.classify (ys.trans (m.at_end j a jn)) with fit|ex
    · exact notFit fit
    · have := ex.2.1; omega
  exact ⟨j,⟨⟨Nat.le_trans off.1 ij,jk,fun p => notPure (p.pull ys)⟩,by omega⟩,same⟩

theorem many_small (m : Mixed s N k r) (c : Start s k r z t) :
    t-14 ≤ count k (Small s t k z) := by
  have pick : ∀ i, ∃ j, i < t-14 → Small s t k z j ∧ (s j).n = i+14 := by
    intro i
    by_cases h : i < t-14
    · obtain ⟨j,a,b⟩ := m.many_sizes c (l:=i+14) (by omega) (by omega)
      exact ⟨j,fun _ => ⟨a,b⟩⟩
    · exact ⟨0,fun t => False.elim (h t)⟩
  apply count_in (fun i => choose (pick i))
  · intro i hi
    have h := (choose_spec (pick i) hi).1
    exact ⟨h.1.2.1,h⟩
  · intro i j a b e
    have x := (choose_spec (pick i) a).2
    have y := (choose_spec (pick j) b).2
    rw [e] at x
    omega

theorem allowance (m : Mixed s N k r) (c : Start s k r z t) :
    ∃ d, 3*t ≤ d+30 ∧ Supply z (t+d) := by
  have h := m.front c (Small s t k z) (fun _ _ a => a)
  have n := m.many_small c
  have := c.three
  let d := 2*(t-1+count k (Small s t k z))-t
  refine ⟨d,by unfold d; omega,?_⟩
  rw [show t+d = 2*(t-1+count k (Small s t k z)) by unfold d; omega]
  exact h

end Mixed

/-- Largest length attainable without a pure z term, including the entire prefix. -/
def Capacity (z : Colour) (m : Nat) : Prop :=
  Supply z m ∧ ∀ l, Supply z l → l ≤ m

theorem capacity_exists {s N} (h : Longest s N) (z) : ∃ m, Capacity z m := by
  have su : Supply z 0 := ⟨s,h.1.cut (Nat.zero_le _),fun _ a => False.elim (by omega)⟩
  obtain ⟨m,_,a,b⟩ := largest (P:=Supply z) ⟨0,Nat.zero_le N,su⟩
  refine ⟨m,a,?_⟩
  intro l e
  apply b l _ e
  obtain ⟨u,g,_⟩ := e
  exact h.2 u l g

theorem Mixed.capacity_lower {s N k r z t m} (h : Mixed s N k r)
    (c : Start s k r z t) (cap : Capacity z m) : 4*t ≤ m+30 := by
  obtain ⟨d,a,b⟩ := h.allowance c
  have := cap.2 _ b
  omega
end Tree3

-- Tree3.Spine
namespace Tree3
variable {X Y : Tree} {p q : Nat} {z : Colour}

/-- Strip an entire top level from the target if the source root lands below it. -/
theorem avoid_top (nz : 0 < X.n) (f : Nat → Nat)
    (b : ∀ x, x ≤ X.n → f x ≤ (graft q Y z).n)
    (inj : ∀ i j, i ≤ X.n → j ≤ X.n → f i = f j → i = j)
    (c : ∀ i, i ≤ X.n → (graft q Y z).col (f i) = X.col i)
    (m : ∀ i j, i ≤ X.n → j ≤ X.n →
        (graft q Y z).meet (f i) (f j) = f (X.meet i j))
    (pos : f 0 ≠ 0) : X ≼ Y := by
  have a : q < f 0 := by
    have r := m 0 1 (Nat.zero_le _) nz
    have ne : f 0 ≠ f 1 := fun h => Nat.zero_ne_one (inj _ _ (Nat.zero_le _) nz h)
    rw [X.root _ nz] at r
    change graftMeet q Y (f 0) (f 1) = f 0 at r
    rw [graftMeet] at r
    split at r <;> omega
  refine descend (q:=q) (t:=z) f b ?_ inj c m
  intro i hi
  have d := (graft q Y z).below _ _ (b i hi) (b _ (Nat.zero_le _))
  rw [(graft q Y z).comm _ _ (b i hi) (b _ (Nat.zero_le _)),
    m _ _ (Nat.zero_le _) hi,X.root _ hi] at d
  omega

theorem side_leaves (e : graft p X z ≼ graft q Y z) (no : ¬ graft p X z ≼ Y) :
    p ≤ q := by
  obtain ⟨f,b,fi,c,m⟩ := e
  have z0 : f 0 = 0 := Classical.byContradiction
    (fun nz => no (avoid_top (X:=graft p X z) (by simp; omega) f b fi c m nz))
  have ok : ∀ i, i < p+1 → i+1 ≤ (graft p X z).n := by
    intro i h; rw [graft_n]; omega
  have pos : ∀ i, i < p+1 → f (i+1) ≠ 0 := by
    intro i hi he
    have := fi _ _ (ok _ hi) (Nat.zero_le _) (he.trans z0.symm)
    omega
  let bin := fun i => if f (i+1) ≤ q then f (i+1)-1 else q
  have len : p+1 ≤ q+1 := by
    apply pigeon bin
    · intro i hi; unfold bin; split <;> omega
    · intro i j hi hj eq
      by_cases same : i=j
      · exact same
      have ni := pos i hi
      have nj := pos j hj
      have ne : f (i+1) ≠ f (j+1) := by
        intro he
        have := fi _ _ (ok _ hi) (ok _ hj) he
        omega
      have h0 : (graft p X z).meet (i+1) (j+1) = 0 := by
        unfold graft
        dsimp only
        rw [graftMeet,if_neg (by omega),if_neg (by omega)]
      have h1 := m _ _ (ok i hi) (ok j hj)
      rw [h0,z0] at h1
      change graftMeet q Y (f (i+1)) (f (j+1)) = 0 at h1
      rw [graftMeet] at h1
      unfold bin at eq
      split at h1 <;> split at eq <;> split at eq <;> omega
  omega

abbrev Profile := Nat → Nat

def weight (v : Profile) : Nat → Nat
  | 0 => 0
  | n+1 => weight v n + v n

def spine (z : Colour) (X : Tree) (v : Profile) : Nat → Tree
  | 0 => X
  | n+1 => graft (v n) (spine z X v n) z

@[simp] theorem spine_size (z X v n) : (spine z X v n).n = X.n+n+weight v n := by
  induction n with
  | zero => simp [spine,weight]
  | succ n ih => rw [spine,graft_n,ih,weight]; omega

theorem spine_positive (nx : 0 < X.n) (z v n) : 0 < (spine z X v n).n := by
  rw [spine_size]; omega

theorem spine_pure (h : Pure z X) (v n) : Pure z (spine z X v n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact graft_pure _ ih

theorem into_spine (z X v n) : X ≼ spine z X v n := by
  induction n with
  | zero => exact Emb.refl _
  | succ n ih => exact ih.trans (base_graft _ _ _)

theorem spine_longer {u v : Profile} (nx : 0 < X.n) {a b} (lt : b < a) :
    ¬ spine z X u a ≼ spine z X v b := by
  induction b generalizing a with
  | zero =>
    intro e
    have := e.size
    rw [spine_size,spine] at this
    omega
  | succ b ih =>
    cases a with
    | zero => omega
    | succ a =>
      intro e
      exact ih (a:=a) (by omega) (peel e (Or.inl (spine_positive nx z u a)))

theorem spine_compare {u v : Profile} (nx : 0 < X.n) {h}
    (e : spine z X u h ≼ spine z X v h) :
    ∀ j, j < h → u j ≤ v j := by
  induction h with
  | zero => intros; omega
  | succ h ih =>
    intro j a
    by_cases eq : j = h
    · subst j
      exact side_leaves e (spine_longer (a:=h+1) (b:=h) nx (by omega))
    · exact ih (peel e (Or.inl (spine_positive nx z u h))) j (by omega)

theorem stem_longer {A : Tree} {u : Profile} {d h}
    (extra : A.n+h < d) : ¬ stem z d X ≼ spine z A u h := by
  induction h generalizing d with
  | zero =>
    intro e
    have := e.size
    rw [stem_n,spine] at this
    omega
  | succ h ih =>
    cases d with
    | zero => omega
    | succ d =>
      intro e
      have pos : 0 < (stem z d X).n := by rw [stem_n]; omega
      exact ih (d:=d) (by omega) (peel e (Or.inl pos))

def guarded (z : Colour) (A : Tree) (v : Profile) (h : Nat) :=
  graft 1 (spine z A v h) z

theorem guarded_compare {A : Tree} {u v h} (nx : 0 < A.n)
    (e : guarded z A u h ≼ guarded z A v h) : ∀ i, i < h → u i ≤ v i :=
  spine_compare nx (peel e (Or.inl (spine_positive nx z u h)))

theorem guarded_avoids {A : Tree} {v h d} (na : ¬ A ≼ X) :
    ¬ guarded z A v h ≼ stem z d X := by
  intro e
  exact na ((into_spine z A v h).trans ((base_graft _ 1 z).trans (fork_stem e)))

theorem avoids_guarded {A : Tree} {v h d} (extra : A.n+h+1 < d) :
    ¬ stem z d X ≼ guarded z A v h := by
  cases d with
  | zero => omega
  | succ d =>
    intro e
    have pos : 0 < (stem z d X).n := by rw [stem_n]; omega
    exact stem_longer (d:=d) (h:=h) (A:=A) (u:=v) (z:=z) (X:=X)
      (by omega) (peel e (Or.inl pos))
end Tree3

-- Tree3.Sparse
namespace Tree3
open Classical

/-- Profile of a non-pure term. The length and total weight are bounded
together. No ordering is required when either input is pure. -/
structure SparseRecord (s : Seq) (N t : Nat) (z : Colour) where
  h : Nat
  code : Tree → Profile
  cost : ∀ i, t ≤ i → i < N → ¬ Pure z (s i) →
    h + weight (code (s i)) h ≤ (s i).n + t
  width : h ≤ t
  restore : ∀ i j, t ≤ i → i < j → j < N →
    ¬ Pure z (s i) → ¬ Pure z (s j) →
    (∀ q, q < h → code (s i) q ≤ code (s j) q) → s i ≼ s j

namespace Mixed
variable {s : Seq} {N k t m : Nat} {r : Shape} {z : Colour}

theorem sparse_impossible (a : Mixed s N k r) (c : Start s k r z t)
    (cap : Capacity z m) (big : 32 ≤ t) (recS : SparseRecord s N t z) : False := by
  let A := s (t-1)
  let d := m-t
  have tk := c.inside
  have kn := a.peak_info.1
  have ht := c.three
  have av : 0 < A.n :=
    ((a.pure_before_peak c.used c.anchor).resolve_right (by omega)).1
  have au : A.n ≤ t-1 := a.longest.1.bound _ (by omega)
  have space := a.capacity_lower c cap
  have width := recS.width
  have dt : 2*t+2 ≤ d := by unfold d; omega
  have extra : A.n + recS.h + 1 < d := by omega
  let F := fun X => if Pure z X then stem z d X
    else guarded z A (recS.code X) recS.h
  have all : ∀ X, Pure z (F X) := by
    intro X
    unfold F
    split
    · exact stem_pure d (by assumption)
    · exact graft_pure 1 (spine_pure c.anchor _ _)
  have size : ∀ i, t ≤ i → i < N → (F (s i)).n ≤ i+d := by
    intro i ti hi
    have b := a.longest.1.bound i hi
    unfold F
    split
    · rw [stem_n]; omega
    · have b' := recS.cost i ti hi (by assumption)
      unfold guarded
      rw [graft_n,spine_size]
      omega
  have bad : ∀ i j, t ≤ i → i < j → j < N → ¬ F (s i) ≼ F (s j) := by
    intro i j ti ij hj
    unfold F
    split <;> split
    · exact fun e => a.longest.1.bad i j ij hj (stem_reflect e)
    · exact avoids_guarded extra
    · exact guarded_avoids (a.longest.1.bad (t-1) j (by omega) hj)
    · intro e
      exact a.longest.1.bad i j ij hj (recS.restore i j ti ij hj
        (by assumption) (by assumption) (guarded_compare av e))
  have impossible := finish a.longest cap.1 (l:=N-t) (fun i => F (s (t+i)))
    (fun _ _ => all _) (by
      intro i hi
      have b := size (t+i) (by omega) (by omega)
      unfold d at b
      dsimp only; omega)
    (fun i j ij jn => bad (t+i) (t+j) (by omega) (by omega) (by omega))
  omega

end Mixed
end Tree3

-- Tree3.Grid
namespace Tree3.Grid
variable {u z a : Colour}

def paint (X : Tree) (c : Nat → Colour) : Tree := {X with col := c}
def three (u : Colour) := (Shape.mk true u u (fun _ => rfl)).tree 2
def two (z u : Colour) := (Shape.mk false z u (by simp)).tree 1
def double (u z : Colour) (n : Nat) :=
  paint ((Mixed.flat z).tree (n+1)) (fun i => if i ≤ 1 then u else z)

def start (a z u : Colour) : Seq
  | 0 => one a
  | 1 => two z u
  | 2 => three u
  | j+3 => double u z (2-j)

def profile (x y w : Nat) : Profile :=
  fun i => if i = 0 then w else if i = 1 then y else x

def grid (u z : Colour) (x y w : Nat) :=
  paint (spine z (one z) (profile x y w) 3) (fun i => if i = 0 then u else z)

@[simp] theorem grid_size (u z x y w) : (grid u z x y w).n = x+y+w+3 := by
  change (spine _ _ _ _).n = _
  rw [spine_size]
  simp [profile,weight,one]
  omega

theorem root_position {A B : Tree} (e : A ≼ B) : ∃ j, j ≤ B.n ∧ A.col 0 = B.col j := by
  obtain ⟨f,b,_,c,_⟩ := e
  exact ⟨_,b 0 (Nat.zero_le _),(c _ (Nat.zero_le _)).symm⟩

theorem no_first {X : Tree} (hz : a ≠ z) (hu : a ≠ u)
    (lab : ∀ i, X.col i = z ∨ X.col i = u) : ¬ one a ≼ X := by
  intro e
  obtain ⟨j,_,eq⟩ := root_position e
  exact (lab j).elim (fun t => hz (eq.trans t)) (fun t => hu (eq.trans t))

theorem no_two {X : Tree} (ne : z ≠ u) (lab : ∀ i j, i < j → X.col j = u → X.col i = u) :
    ¬two z u ≼ X := by
  rintro ⟨f,b,fi,c,m⟩
  have l : 1 ≤ (two z u).n := Nat.le_refl _
  have lt := respect b fi m (Nat.zero_le _) l (by omega) ((two z u).root _ l)
  have c0 : X.col (f 0) = z := c 0 (Nat.zero_le _)
  have c1 : X.col (f 1) = u := c 1 l
  exact ne (c0.symm.trans (lab _ _ lt c1))

theorem start_ok (az : a ≠ z) (au : a ≠ u) (zu : z ≠ u) :
    Good (start a z u) 6 := by
  constructor
  · intro i hi
    match i with
    | 0 => exact Nat.le_refl _
    | 1 => exact Nat.le_refl _
    | 2 => exact Nat.le_refl _
    | j+3 => change 2-j+1 ≤ j+3; omega
  · intro i j ij hj
    match i,j with
    | 0,1 =>
      apply no_first az au
      intro i
      simp [start,two,Shape.tree,Shape.colour]
      by_cases h : i = 0 <;> simp [h]
    | 0,2 =>
      apply no_first az au
      intro i; simp [start,three,Shape.tree,Shape.colour]
    | 0,j+3 =>
      apply no_first az au
      intro i; simp [start,double,paint]; by_cases h : i ≤ 1 <;> first | (left; intro v; omega) | (right; intro v; omega)
    | 1,2 =>
      apply no_two zu
      intro i j _ _; simp [start,three,Shape.tree,Shape.colour]
    | 1,j+3 =>
      apply no_two zu
      intro h l lt
      change (if l ≤ 1 then u else z) = u → (if h ≤ 1 then u else z) = u
      split <;> split <;> first | omega | simp [zu]
    | 2,j+3 =>
      rintro ⟨f,_,fi,c,_⟩
      have le : 3 ≤ 2 := by
        apply pigeon f
        · intro i h
          have eq := c i (Nat.le_of_lt_succ h)
          change (if f i ≤ 1 then u else z) = (if i = 0 then u else u) at eq
          simp only [ite_self] at eq
          split at eq
          · omega
          · exact False.elim (zu eq)
        · exact fun i l hi hl => fi _ _ (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hl)
      omega
    | i+3,j+3 =>
      intro e
      have b := e.size
      change 2-i+1 ≤ 2-j+1 at b
      omega
    | _,0 => omega
    | _+1,1 => omega
    | _+2,2 => omega

theorem start_impure (az : a ≠ z) (zu : z ≠ u) (i) : ¬Pure z (start a z u i) := by
  intro h
  match i with
  | 0 => exact az (h _ (Nat.zero_le _))
  | 1 => exact zu (h 1 (Nat.le_refl _)).symm
  | 2 => exact zu (h 0 (Nat.zero_le _)).symm
  | _+3 => exact zu (h 0 (Nat.zero_le _)).symm

theorem grid_impure (zu : z ≠ u) (x y w) : ¬Pure z (grid u z x y w) :=
  fun h => zu (h 0 (Nat.zero_le _)).symm

theorem start_free (az : a ≠ z) (au : a ≠ u) (zu : z ≠ u)
    (i x y w : Nat) : ¬start a z u i ≼ grid u z x y w := by
  match i with
  | 0 =>
    apply no_first az au
    intro l; simp [grid,paint]; by_cases h : l = 0 <;> simp [h]
  | 1 =>
    apply no_two zu
    intro j l jl
    change (if l=0 then u else z) = u → _
    rw [if_neg (by omega)]
    exact fun e => False.elim (zu e)
  | i+2 =>
    rintro ⟨f,_,fi,c,_⟩
    have first : 1 ≤ (start a z u (i+2)).n := by
      cases i
      · exact Nat.le_succ _
      · change 1 ≤ _+1; omega
    have both : ∀ j, j ≤ 1 → (start a z u (i+2)).col j = u := by
      intro j hj
      cases i
      · simp [start,three,Shape.tree,Shape.colour]
      · change (if j ≤ 1 then u else z) = u
        exact if_pos hj
    have zero : ∀ j, j ≤ 1 → f j = 0 := by
      intro j hj
      have eq := (c _ (Nat.le_trans hj first)).trans (both j hj)
      change (if f j = 0 then u else z) = u at eq
      split at eq
      · assumption
      · exact False.elim (zu eq)
    exact Nat.zero_ne_one (fi _ _ (Nat.zero_le _) first
      ((zero 0 (by omega)).trans (zero 1 (by omega)).symm))

theorem compare {x y w X Y W : Nat} (e : grid u z x y w ≼ grid u z X Y W) :
    x ≤ X ∧ y ≤ Y ∧ w ≤ W := by
  let A := one z
  have allZ : Pure z A := by intro i _; simp [A,one,Shape.tree,Shape.colour]
  have s : spine z A (profile x y w) 3 ≼ spine z A (profile X Y W) 3 := by
    obtain ⟨f,b,fi,_,m⟩ := e
    exact ⟨f,b,fi,fun i hi =>
      (spine_pure allZ (profile X Y W) 3 _ (b _ hi)).trans
        (spine_pure allZ (profile x y w) 3 _ hi).symm,m⟩
  have avoid : ∀ n m : Nat, n < m → ¬spine z A (profile x y w) m ≼
      spine z A (profile X Y W) n := by
    intro n
    induction n with
    | zero =>
      intro m lt t
      have b := t.size
      rw [spine_size,spine] at b
      omega
    | succ n ih =>
      intro m lt t
      cases m with
      | zero => omega
      | succ m =>
        apply ih m (by omega)
        exact peel t (Or.inl (by rw [spine_size]; omega))
  have eq2 : spine z A (profile x y w) 2 ≼ spine z A (profile X Y W) 2 :=
    peel s (Or.inl (by rw [spine_size]; omega))
  have eq1 : spine z A (profile x y w) 1 ≼ spine z A (profile X Y W) 1 :=
    peel eq2 (Or.inl (by rw [spine_size]; omega))
  exact ⟨side_leaves s (avoid 2 3 (by omega)),
    side_leaves eq2 (avoid 1 2 (by omega)),side_leaves eq1 (avoid 0 1 (by omega))⟩
end Tree3.Grid

-- Tree3.Growth
set_option exponentiation.threshold 70000
namespace Tree3.Grid
variable {u z a : Colour} {n x y : Nat}

/-- A prefix which leaves every lexicographically smaller row free. -/
def Ready (u z : Colour) (n x y : Nat) :=
  ∃ s : Seq, Good s n ∧ (∀ i, i < n → ¬ Pure z (s i)) ∧
    ∀ i, i < n → ∀ X Y w, X < x ∨ (X = x ∧ Y < y) → ¬ s i ≼ grid u z X Y w

theorem row (ne : z ≠ u) (h : Ready u z n x (y+1)) (size : x+y+2 ≤ n) :
    Ready u z (n + (n-(x+y+2))) x y := by
  obtain ⟨s,g,np,fr⟩ := h
  let l := n-(x+y+2)
  let v := fun j => grid u z x y (l-1-j)
  refine ⟨splice s n v,g.append ?_ ?_ ?_,?_,?_⟩
  · intro j hj
    unfold v l
    rw [grid_size]
    omega
  · intro i j ij hj e
    have a := (compare e).2.2
    unfold l at a
    omega
  · exact fun i j hi _ => fr i hi x y _ (Or.inr ⟨rfl,Nat.lt_succ_self _⟩)
  · intro i hi
    unfold splice
    split
    · exact np i (by omega)
    · exact grid_impure ne _ _ _
  · intro i hi X Y w p
    unfold splice
    split
    · exact fr _ (by omega) _ _ _ (by omega)
    · intro e
      obtain ⟨q,r,_⟩ := compare e
      omega

theorem rows (ne : z ≠ u) (x y r : Nat)
    (ready : Ready u z (x+y+1+2^r) x (y+1)) :
    Ready u z (x+2^(r+y+1)) x 0 := by
  induction y generalizing r with
  | zero =>
    have p := Nat.pow_pos (n:=r) (by decide : 0 < 2)
    have a := row ne ready (by omega)
    rw [show x+0+1+2^r + (x+0+1+2^r-(x+0+2)) = x+2^(r+0+1) by
      rw [Nat.add_zero r,Nat.pow_succ]; omega] at a
    exact a
  | succ y ih =>
    have p := Nat.pow_pos (n:=r) (by decide : 0 < 2)
    have a := row ne ready (by omega)
    have e : x+(y+1)+1+2^r + (x+(y+1)+1+2^r-(x+(y+1)+2)) =
        x+y+1+2^(r+1) := by rw [Nat.pow_succ]; omega
    rw [e] at a
    rw [show r+(y+1)+1 = r+1+y+1 by omega]
    exact ih (r+1) a

theorem stage (ne : z ≠ u) (x v : Nat) (b : 2 ≤ v)
    (start : Ready u z (x+1+v) x (v-1)) :
    Ready u z (x+2^v) x 0 := by
  have s : Ready u z (x+(v-2)+1+2^1) x (v-2+1) := by
    rw [show x+(v-2)+1+2^1 = x+1+v by omega,show v-2+1=v-1 by omega]
    exact start
  have a := rows ne x (v-2) 1 s
  rw [show 1+(v-2)+1 = v by omega] at a
  exact a

theorem shift {x v} (s : Ready u z ((x+1)+v) (x+1) 0) :
    Ready u z (x+1+v) x (v-1) := by
  obtain ⟨seq,g,np,fr⟩ := s
  exact ⟨seq,g,np,fun i hi X Y w p => fr i hi X Y w (Or.inl (by omega))⟩

theorem colours (z : Colour) : ∃ a u : Colour, a ≠ z ∧ a ≠ u ∧ z ≠ u := by
  by_cases h : z = 0
  · subst z; exact ⟨1,2,by decide,by decide,by decide⟩
  by_cases h' : z = 1
  · subst z; exact ⟨0,2,by decide,by decide,by decide⟩
  exact ⟨0,1,Ne.symm h,by decide,h'⟩

theorem huge (z : Colour) : Supply z (2^65536) := by
  obtain ⟨a,u,az,au,zu⟩ := colours z
  have s : Ready u z 6 3 1 :=
    ⟨start a z u,start_ok az au zu,fun i _ => start_impure az zu i,
      fun i _ X Y w _ => start_free az au zu i X Y w⟩
  have p := stage zu 3 2 (by decide) s
  have q := stage zu 2 4 (by decide) (shift (x:=2) (v:=4) p)
  have r := stage zu 1 16 (by decide) (shift (x:=1) (v:=16) q)
  have l := stage zu 0 65536 (by decide) (shift (x:=0) (v:=65536) r)
  rw [Nat.zero_add] at l
  obtain ⟨w,g,n,_⟩ := l
  exact ⟨w,g,n⟩

theorem enough {t : Nat} (ht : t < 2^512) : t-1+t^7 ≤ 2^65536 := by
  have a := Nat.pow_le_pow_left (Nat.le_of_lt ht) 7
  rw [← Nat.pow_mul] at a
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (show 512 ≤ 512*7 by decide)
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 512*7+1 ≤ 65536 by decide))
  rw [Nat.pow_succ 2 (512*7),Nat.mul_two]
  exact Nat.add_le_add (Nat.le_trans (Nat.sub_le t 1) (Nat.le_trans (Nat.le_of_lt ht) b)) a
end Tree3.Grid

-- Tree3.Tower
set_option exponentiation.threshold 70000
namespace Tree3
def tower : Nat → Nat
  | 0 => 1
  | n+1 => 2^(tower n)

theorem exponential (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [Nat.pow_succ]; omega

theorem tower_ge (n : Nat) : n+1 ≤ tower n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tower]
    have := exponential (tower n)
    omega

theorem tower_mono {x y} (le : x ≤ y) : tower x ≤ tower y := by
  induction le with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rename_i v
    have := exponential (tower v)
    rw [tower]; omega

/-- Coordinates need only compare within a row or in the lexicographic direction.
The cost includes the change from x,y,w to x,x+y,x+y+w. -/
structure Triple where
  F : Nat → Nat → Nat → Tree
  size : ∀ x y w, (F x y w).n ≤ 3*x + 2*y + w + 20
  order : ∀ x y w X Y W, F x y w ≼ F X Y W →
    x < X ∨ (x = X ∧ (y < Y ∨ (y = Y ∧ w ≤ W)))

namespace Triple
variable (G : Triple)
def OpenRows (n x y : Nat) :=
  ∃ s : Seq, Good s n ∧ ∀ i, i < n → ∀ X Y W,
    X < x ∨ (X = x ∧ Y < y) → ¬ s i ≼ G.F X Y W

def OpenStage (n x : Nat) :=
  ∃ s : Seq, Good s n ∧ ∀ i, i < n → ∀ X Y W, X ≤ x → ¬ s i ≼ G.F X Y W

theorem nextRow {n x y l : Nat} (a : G.OpenRows n x (y+1))
    (room : 3*x+2*y+19+l ≤ n) : G.OpenRows (n+l) x y := by
  obtain ⟨s,g,ok⟩ := a
  let u := fun j => G.F x y (l-1-j)
  refine ⟨splice s n u,g.append ?_ ?_ ?_,?_⟩
  · intro j hj
    exact Nat.le_trans (G.size x y (l-1-j)) (by omega)
  · intro i j ij hj e
    have := G.order _ _ _ _ _ _ e; omega
  · exact fun i j hi _ => ok i hi x y _ (Or.inr ⟨rfl,Nat.lt_succ_self _⟩)
  · intro i hi X Y W q
    unfold splice
    split
    · exact ok _ (by omega) _ _ _ (by omega)
    · intro e; have := G.order _ _ _ _ _ _ e; omega

theorem allRows {n x y r : Nat} (a : G.OpenRows n x (y+1))
    (room : 3*x + 2*y + 19 + 2^r ≤ n) :
    ∃ m, G.OpenRows m x 0 ∧ 3*x+19+2^(r+y+1) ≤ m := by
  induction y generalizing n r with
  | zero =>
    refine ⟨_,G.nextRow a room,?_⟩
    rw [Nat.add_zero r,Nat.pow_succ]; omega
  | succ y ih =>
    have start := G.nextRow a room
    rw [show r+(y+1)+1 = (r+1)+y+1 by omega]
    exact ih (r:=r+1) start (by rw [Nat.pow_succ]; omega)

theorem oneStage {n x r : Nat} (a : G.OpenStage n x)
    (room : 3*x+22+2*tower r ≤ n) :
    ∃ m, G.OpenRows m x 0 ∧ 3*x+19+2*tower (r+1) ≤ m := by
  obtain ⟨s,g,fr⟩ := a
  have ready : G.OpenRows n x (tower r+1) :=
    ⟨s,g,fun i hi X Y W q => fr _ hi X Y W (by omega)⟩
  obtain ⟨m,b,c⟩ := G.allRows (r:=0) ready (by rw [Nat.pow_zero]; omega)
  rw [Nat.zero_add,Nat.pow_succ,Nat.mul_comm (2^tower r) 2] at c
  exact ⟨m,b,c⟩

theorem stages {n x r : Nat} (a : G.OpenStage n x)
    (room : 3*x+22+2*tower r ≤ n) :
    ∃ m, (∃ s, Good s m) ∧ tower (r+x+1) < m := by
  induction x generalizing n r with
  | zero =>
    obtain ⟨m,⟨s,g,_⟩,big⟩ := G.oneStage a room
    rw [Nat.add_zero r]
    exact ⟨m,⟨s,g⟩,by omega⟩
  | succ x ih =>
    obtain ⟨m,⟨s,g,fr⟩,big⟩ := G.oneStage a room
    have b : G.OpenStage m x :=
      ⟨s,g,fun i hi X Y W le => fr i hi X Y W (Or.inl (Nat.lt_succ_of_le le))⟩
    rw [show r+(x+1)+1 = (r+1)+x+1 by omega]
    exact ih b (by omega)
end Triple

def monochrome (z : Colour) : Triple where
  F := Grid.grid z z
  size := by intros; rw [Grid.grid_size]; omega
  order := by
    intro x y w X Y W e
    obtain ⟨a,b,c⟩ := Grid.compare e; omega

theorem tall {s N} (h : Longest s N) : tower 64 < N := by
  obtain ⟨u,g,p⟩ := Grid.huge 0
  have a : (monochrome 0).OpenStage (2^65536) 64 := by
    refine ⟨u,g,?_⟩
    intro i hi X Y W _ e
    have q : Pure 0 (Grid.grid 0 0 X Y W) := by
      intro j _; simp [Grid.grid,Grid.paint]
    exact p _ hi (q.pull e)
  obtain ⟨m,⟨v,hv⟩,gt⟩ := (monochrome 0).stages (r:=0) a
    (Nat.le_trans (by decide : 3*64+22+2*tower 0 ≤ 2^8)
     (Nat.pow_le_pow_right (by decide) (by decide)))
  exact Nat.lt_of_le_of_lt (tower_mono (by decide : 64 ≤ 0+64+1))
    (Nat.lt_of_lt_of_le gt (h.2 _ _ hv))

def Thin (m : Nat) (T : Tree) : Prop :=
  ∀ G : Triple, ∃ x y w Y, Y.n < m ∧ Y ≼ G.F x y w ∧ ¬Y ≼ T

theorem thin_at_scale {s N h} (a : Longest s N) (top : N ≤ tower h)
    (hh : 65 ≤ h) {i} (ok : i < N) (size : 128*h ≤ (s i).n) :
    Thin (128*h) (s i) := by
  intro G
  apply Classical.byContradiction
  intro no
  have b := a.1.bound _ ok
  have start : G.OpenStage (128*h) h := by
    refine ⟨s,a.1.cut (by omega),?_⟩
    intro j hj x y w _ e
    have := a.1.bound j (by omega)
    exact no ⟨x,y,w,s j,by omega,e,a.1.bad j i (by omega) ok⟩
  obtain ⟨m,⟨v,hv⟩,big⟩ := G.stages (r:=0) start (by rw [tower]; omega)
  have := Nat.le_trans (a.2 _ _ hv) top
  have := tower_mono (show h ≤ 0+h+1 by omega)
  omega
end Tree3

-- Tree3.Geometry
namespace Tree3
open Classical

/-- The scale and colour restrictions used for local edits, independent of
an extremal sequence. For indices beyond the first two, a colour is absent
and an ordered pair among the other two colours is excluded. -/
def Restricted (X : Tree) :=
  X.n ≤ 1 ∨ ∃ (a : Colour) (Y : Tree),
    (∀ i, i ≤ X.n → X.col i ≠ a) ∧ Y.n = 1 ∧ (∀ i, i ≤ Y.n → Y.col i ≠ a) ∧ ¬Y ≼ X

def ClassAt (h k : Nat) (X : Tree) : Prop :=
  Restricted X ∧ g X ≤ k ∧ (128*h ≤ X.n → Thin (128*h) X)

/-- A large supply of pairwise inequivalent shapes, without any order on them. -/
def Rich (h k : Nat) : Prop :=
  ∃ (n : Nat) (f : Seq), tower (h-1) < n ∧
    (∀ i, i < n → ClassAt h k (f i)) ∧
    ∀ i j, i < n → j < n → Same (f i) (f j) → i = j

theorem restricted_term {s N} (q : Good s N) {i} (hi : i < N) : Restricted (s i) := by
  by_cases b : i ≤ 1
  · exact Or.inl (Nat.le_trans (q.bound _ hi) b)
  right
  have f : 1 < N := by omega
  have a := first_removed q (by decide : 0 < 1) f
  have c : ∀ j, j ≤ (s i).n → (s i).col j ≠ (s 0).col 0 :=
    fun j hj => Ne.symm (first_removed q (by omega) hi j hj)
  have bound := q.bound 1 f
  by_cases eq : (s 1).n = 1
  · exact ⟨_,s 1,c,eq,fun l hl => Ne.symm (a _ hl),q.bad _ _ (by omega) hi⟩
  let r := Shape.mk true ((s 1).col 0) ((s 1).col 0) (fun _ => rfl)
  have col : Pure ((s 1).col 0) (r.tree 1) := by
    intro j _; simp [r,Shape.tree,Shape.colour]
  have pair : s 1 ≼ r.tree 1 :=
    (single_iff (by omega : (s 1).n = 0)).2 ⟨0,Nat.zero_le _,rfl⟩
  exact ⟨_,r.tree 1,c,rfl,fun l hl =>
    fun e => a _ (Nat.zero_le _) (e.symm.trans (col _ hl)),
    fun e => q.bad 1 i (by omega) hi (pair.trans e)⟩

theorem same_index {s N i j} (q : Good s N) (a : i < N) (b : j < N)
    (e : Same (s i) (s j)) : i = j := by
  by_cases u : i < j
  · exact False.elim (q.bad _ _ u b e.1)
  by_cases v : j < i
  · exact False.elim (q.bad _ _ v a e.2)
  omega

theorem scale {s N k} (a : Longest s N) (bound : ∀ i, i < N → g (s i) ≤ k) :
    ∃ h, 65 ≤ h ∧ Rich h k ∧ ∀ i, i < N → ClassAt h k (s i) := by
  have g := tower_ge N
  obtain ⟨h,_,up,low⟩ := first_witness (P:=fun n => N ≤ tower n)
    ⟨N,Nat.le_refl _,by omega⟩
  have big : 65 ≤ h := by
    have := tall a
    apply Nat.le_of_not_lt
    intro u
    have := tower_mono (show h ≤ 64 by omega)
    omega
  have down : tower (h-1) < N := Nat.lt_of_not_ge (low (h-1) (by omega))
  have ok : ∀ i, i < N → ClassAt h k (s i) :=
    fun i hi => ⟨restricted_term a.1 hi,bound i hi,thin_at_scale a up big hi⟩
  exact ⟨h,big,⟨N,s,down,ok,fun _ _ x y t => same_index a.1 x y t⟩,ok⟩

/-- Remaining single-tree statement for the double count.
Local edits are requested on all large trees in the class, not on a
particular longest sequence. The inverse map need only recover the input
up to mutual embedding. -/
structure Geometry (h k : Nat) where
  w : Nat
  L : Nat
  D : Nat
  width : 0 < w
  many : 2 * (D * (4*w)) < L
  cap : ∀ X, ClassAt h k X → X.n ≤ k + w*w
  cut : Tree → Nat → Tree
  tag : Tree → Nat → Nat
  valid : ∀ X j, ClassAt h k X → k < X.n → j < L →
    cut X j ≼ X ∧ tag X j < D ∧
    ∀ r : Shape, ¬ X ≼ r.tree k → ¬ cut X j ≼ r.tree k
  recover : ∀ X Y j m, ClassAt h k X → ClassAt h k Y → k < X.n → k < Y.n →
    j < L → m < L → Same (cut X j) (cut Y m) → tag X j = tag Y m →
    g X = g Y → Same X Y ∧ j = m
  grow : Tree → Nat → Tree
  grows : ∀ X j, ClassAt h k X → k < X.n → g X + 2*w ≤ k → j < w*w →
    grow X j ≼ X ∧ (grow X j).n ≤ k ∧ g X - w ≤ g (grow X j) ∧
    ∀ r : Shape, ¬ grow X j ≼ r.tree k
  distinct : ∀ X j m, ClassAt h k X → k < X.n → g X + 2*w ≤ k → j < w*w → m < w*w →
    Same (grow X j) (grow X m) → j = m

def GeometryLemma : Prop := ∀ h k, 65 ≤ h → 0 < k → Rich h k → Nonempty (Geometry h k)

theorem Geometry.localize {s N h k} (u : Geometry h k) (q : Good s N)
    (ok : ∀ i, i < N → ClassAt h k (s i)) (r : Shape) :
    Nonempty (r.LocalBounds s k N) := by
  refine ⟨⟨u.w,u.L,u.D,u.width,u.many,fun _ a => u.cap _ (ok _ a),
    fun i => u.cut (s i),fun i => u.tag (s i),?_,?_,fun i => u.grow (s i),?_,?_⟩⟩
  · intro i j x a
    obtain ⟨b,c,d⟩ := u.valid _ j (ok _ x.1.2.1) x.2 a
    exact ⟨⟨b,d r x.1.2.2⟩,c⟩
  · intro i l j m x y a b c d e
    obtain ⟨f,g⟩ := u.recover _ _ _ _ (ok _ x.1.2.1) (ok _ y.1.2.1) x.2 y.2 a b c d e
    exact ⟨same_index q x.1.2.1 y.1.2.1 f,g⟩
  · intro i j x a b
    obtain ⟨e,c,d,f⟩ := u.grows _ j (ok _ x.1.2.1) x.2 a b
    exact ⟨⟨e,f r⟩,c,d⟩
  · intro i j m x a b c
    exact u.distinct _ _ _ (ok _ x.1.2.1) x.2 a b c
end Tree3

-- Tree3.Branch
namespace Tree3
open Classical
variable {X : Tree} {P : Nat → Prop} {i j k : Nat}

/-- Ancestor relation including equality and range information. -/
def Anc (X : Tree) (i j : Nat) : Prop :=
  i ≤ X.n ∧ j ≤ X.n ∧ X.meet i j = i

theorem Anc.le (a : Anc X i j) : i ≤ j := by
  have q := X.below _ _ a.2.1 a.1
  rw [X.comm _ _ a.2.1 a.1,a.2.2] at q
  exact q

theorem Anc.trans (a : Anc X i j) (b : Anc X j k) : Anc X i k := by
  have e := X.assoc i j k a.1 b.1 b.2.1
  rw [a.2.2,b.2.2,a.2.2] at e
  exact ⟨a.1,b.2.1,e⟩

theorem Anc.refl (h : i ≤ X.n) : Anc X i i := ⟨h,h,X.idem i h⟩

theorem Anc.meet (a : Anc X i j) (b : Anc X i k) : Anc X i (X.meet j k) := by
  have e := X.assoc i j k a.1 a.2.1 b.2.1
  rw [a.2.2,b.2.2] at e
  exact ⟨a.1,X.bound a.2.1 b.2.1,e.symm⟩

def Child (X : Tree) (i j : Nat) : Prop :=
  Anc X i j ∧ i ≠ j ∧ ∀ v, Anc X i v → Anc X v j → v = i ∨ v = j

theorem child_exists (a : Anc X i j) (ne : i ≠ j) :
    ∃ v, Child X i v ∧ Anc X v j := by
  let P := fun v => Anc X i v ∧ Anc X v j ∧ i ≠ v
  obtain ⟨v,_,⟨p,q,r⟩,min⟩ := first_witness (P:=P) (n:=X.n)
    ⟨j,a.2.1,a,Anc.refl a.2.1,ne⟩
  refine ⟨v,⟨p,r,?_⟩,q⟩
  intro u x y
  by_cases e : u = i
  · exact Or.inl e
  right
  have := y.le
  exact Classical.byContradiction (fun h => min u (by omega) ⟨x,y.trans q,Ne.symm e⟩)

theorem meet_left (p : j ≤ X.n) (q : k ≤ X.n) : Anc X (X.meet j k) j := by
  refine ⟨X.bound p q,p,?_⟩
  rw [X.comm _ j (X.bound p q) p,← X.assoc j j k p p q,X.idem j p]

theorem sibling_meet (b : Child X i j) (c : Child X i k) (neq : j ≠ k) :
    X.meet j k = i := by
  have p := b.1.2.1
  have q := c.1.2.1
  have h := b.1.meet c.1
  have f := b.2.2 _ h (meet_left p q)
  have g := meet_left (X:=X) q p
  rw [X.comm _ _ q p] at g
  exact f.elim id (fun e => (c.2.2 _ h g).resolve_right (fun v => neq (e.symm.trans v)))

theorem index_le {x y} (u : x < card X P) (v : y < card X P) (le : x ≤ y) :
    atIdx X.total P x ≤ atIdx X.total P y := by
  by_cases h : x=y
  · subst x; exact Nat.le_refl _
  · exact Nat.le_of_lt (idx_strict (by omega) v)

theorem split3 (X : Tree) (P : Nat → Prop) (m : Nat)
    (b : ∀ c : Colour, card X (fun i => P i ∧ X.col i = c) ≤ m) :
    card X P ≤ 3*m := by
  let U := fun i => P i ∧ X.col i = 0
  let V := fun i => P i ∧ X.col i = 1
  let W := fun i => P i ∧ X.col i = 2
  have a : card X P ≤ card X U + card X (fun i => V i ∨ W i) := by
    apply count_union
    intro i _ p
    have t : X.col i = 0 ∨ X.col i = 1 ∨ X.col i = 2 := by
      simp only [Fin.ext_iff]; omega
    exact t.imp (fun h => ⟨p,h⟩) (fun r => r.imp (fun h => ⟨p,h⟩) (fun h => ⟨p,h⟩))
  have d : card X (fun i => V i ∨ W i) ≤ card X V + card X W :=
    count_union (fun _ _ t => t)
  have e : card X U ≤ m := b 0
  have f : card X V ≤ m := b 1
  have g : card X W ≤ m := b 2
  omega

def depth (X : Tree) (v : Nat) := fun i => Anc X i v

theorem depth_le (X : Tree) (v : Nat) : card X (depth X v) ≤ 3*(g X+1) := by
  apply split3
  intro c
  let P := fun i => Anc X i v ∧ X.col i = c
  change card X P ≤ g X+1
  apply Nat.le_of_not_lt
  intro gt
  let f := atIdx X.total P
  have atP : ∀ i, i ≤ g X+1 → P (f i) :=
    fun i a => (idx_spec (P:=P) (n:=X.total) (i:=i) (Nat.lt_of_le_of_lt a gt)).2
  let r := Shape.mk true c c (fun _ => rfl)
  have e : BasicAt X (g X+1) := by
    refine ⟨r,f,fun i a => (atP i a).1.1,?_,?_,?_⟩
    · exact fun i j a b h => idx_inj (Nat.lt_of_le_of_lt a gt) (Nat.lt_of_le_of_lt b gt) h
    · intro i a
      change X.col (f i) = (if i=0 then c else c)
      simpa using (atP i a).2
    · intro i j a b
      have aa := Nat.lt_of_le_of_lt a gt
      have bb := Nat.lt_of_le_of_lt b gt
      have x := (atP i a).1
      have y := (atP j b).1
      have o := X.chain _ _ _ x.1 y.1 x.2.1 x.2.2 y.2.2
      change X.meet (f i) (f j) = f (min i j)
      by_cases ij : i ≤ j
      · have u : f i ≤ f j := index_le aa bb ij
        have w := X.below _ _ x.1 y.1
        rw [Nat.min_eq_left ij]; omega
      · have u : f j ≤ f i := index_le bb aa (by omega)
        have w := X.below _ _ y.1 x.1
        rw [X.comm _ _ y.1 x.1] at w
        rw [Nat.min_eq_right (by omega)]; omega
  have := e.le; omega

theorem degree_le (X : Tree) {v : Nat} (hv : v ≤ X.n) :
    card X (Child X v) ≤ 3*g X := by
  apply split3
  intro c
  let P := fun i => Child X v i ∧ X.col i = c
  change card X P ≤ g X
  apply Nat.le_of_not_lt
  intro gt
  let f := atIdx X.total P
  have atP : ∀ i, i ≤ g X → P (f i) :=
    fun i a => (idx_spec (P:=P) (n:=X.total) (i:=i) (Nat.lt_of_le_of_lt a gt)).2
  have inj : ∀ i j, i ≤ g X → j ≤ g X → f i = f j → i = j :=
    fun i j a b h => idx_inj (Nat.lt_of_le_of_lt a gt) (Nat.lt_of_le_of_lt b gt) h
  let r := Shape.mk false (X.col v) c (by simp)
  let u : Nat → Nat := fun n => match n with | 0 => v | j+1 => f j
  have e : BasicAt X (g X+1) := by
    refine ⟨r,u,?_,?_,?_,?_⟩
    · rintro (_|i) a
      · exact hv
      · exact (atP i (Nat.le_of_succ_le_succ a)).1.1.2.1
    · rintro (_|i) (_|j) a b h
      · rfl
      · exact False.elim ((atP _ (Nat.le_of_succ_le_succ b)).1.2.1 h)
      · exact False.elim ((atP _ (Nat.le_of_succ_le_succ a)).1.2.1 h.symm)
      · exact congrArg Nat.succ (inj _ _ (Nat.le_of_succ_le_succ a) (Nat.le_of_succ_le_succ b) h)
    · rintro (_|i) a
      · rfl
      · exact (atP i (Nat.le_of_succ_le_succ a)).2
    · rintro (_|i) (_|j) a b
      · exact X.idem _ hv
      · exact (atP j (Nat.le_of_succ_le_succ b)).1.1.2.2
      · have d := (atP i (Nat.le_of_succ_le_succ a)).1.1
        exact (X.comm _ _ d.2.1 hv).trans d.2.2
      · have x := Nat.le_of_succ_le_succ a
        have y := Nat.le_of_succ_le_succ b
        change X.meet (f i) (f j) = u (if i+1=j+1 then i+1 else 0)
        split
        · have : i = j := by omega
          subst j; exact X.idem _ (atP _ x).1.1.2.1
        · exact sibling_meet (atP _ x).1 (atP _ y).1 (fun q =>
            (by omega : i ≠ j) (inj _ _ x y q))
  have := e.le; omega
end Tree3

-- Tree3.Mass
namespace Tree3
open Classical
def cone (X : Tree) (v : Nat) := Anc X v

theorem depth_rises {X : Tree} {v x} (e : Child X v x) :
    card X (depth X v) < card X (depth X x) := by
  have b : card X (depth X v) ≤ count X.total
      (fun i => depth X x i ∧ ¬ i = x) := by
    apply count_mono
    intro i _ a
    refine ⟨Anc.trans a e.1,?_⟩
    intro eq
    subst i
    have := Anc.le a
    have := e.1.le
    exact e.2.1 (by omega)
  have ones : 0 < count X.total (fun i => depth X x i ∧ i = x) :=
    count_pos (Nat.lt_succ_of_le e.1.2.1) ⟨Anc.refl e.1.2.1,rfl⟩
  have split := count_split X.total (depth X x) (fun i => i=x)
  unfold card at *
  omega

theorem cone_bound {X : Tree} {v M}
    (h : ∀ i, Child X v i → card X (cone X i) ≤ M) :
    card X (cone X v) ≤ 1 + card X (Child X v) * M := by
  let P := fun i => cone X v i ∧ i ≠ v
  let Q := Child X v
  have f : ∀ i, ∃ a b, P i →
      a < card X Q ∧ b < M ∧ atIdx X.total (cone X (atIdx X.total Q a)) b = i := by
    intro i
    by_cases p : P i
    · obtain ⟨l,c,d⟩ := child_exists p.1 (Ne.symm p.2)
      obtain ⟨a,ba,e⟩ := idx_onto (P:=Q) (n:=X.total) (Nat.lt_succ_of_le c.1.2.1) c
      obtain ⟨b,bb,r⟩ := idx_onto (P:=cone X l) (n:=X.total) (Nat.lt_succ_of_le d.2.1) d
      rw [← e] at r
      exact ⟨a,b,fun _ => ⟨ba,Nat.lt_of_lt_of_le bb (h _ c),r⟩⟩
    · exact ⟨0,0,fun t => False.elim (p t)⟩
  let a := fun i => choose (f i)
  let b := fun i => choose (choose_spec (f i))
  have ok : ∀ i, P i → a i < card X Q ∧ b i < M ∧
      atIdx X.total (cone X (atIdx X.total Q (a i))) (b i) = i :=
    fun i => choose_spec (choose_spec (f i))
  have u : card X P ≤ M * card X Q := by
    apply count_out _ (fun i => M * a i + b i)
    · intro i _ p; exact pack_lt (ok i p).1 (ok i p).2.1
    · intro i j _ _ p q e
      obtain ⟨x,y⟩ := pack_eq (ok i p).2.1 (ok j q).2.1 e
      have a1 := (ok i p).2.2
      rw [x,y] at a1
      exact a1.symm.trans (ok j q).2.2
  have lo : card X (cone X v) ≤ count X.total (fun i => i=v) + card X P := by
    apply count_union
    intro i hi c
    by_cases e : i = v
    · exact Or.inl e
    · exact Or.inr ⟨c,e⟩
  rw [Nat.mul_comm] at u
  exact Nat.le_trans lo (Nat.add_le_add count_one u)

def branching (k : Nat) := 3*(k+1)+1

theorem cone_total (X : Tree) (h v : Nat) (hv : v ≤ X.n)
    (a : 3*(g X+1) ≤ card X (depth X v) + h) :
    card X (cone X v) ≤ (branching (g X))^h := by
  induction h generalizing v with
  | zero =>
    rw [Nat.pow_zero]
    refine Nat.le_trans ?_ (count_one (n:=X.total) (x:=v))
    apply count_mono
    intro i _ e
    apply byContradiction
    intro ne
    obtain ⟨j,t,_⟩ := child_exists e (Ne.symm ne)
    have := depth_rises t
    have := depth_le X j
    omega
  | succ h ih =>
    let B := branching (g X)
    have b : 3*g X + 1 ≤ B := by unfold B branching; omega
    have pos : 0 < B^h := Nat.pow_pos (by omega)
    have cone : ∀ l, Child X v l → card X (cone X l) ≤ B^h := by
      intro l c
      have := depth_rises c
      exact ih l c.1.2.1 (by omega)
    have u := cone_bound cone
    have p := degree_le X hv
    have q := Nat.mul_le_mul_right (B^h) (show card X (Child X v) + 1 ≤ B by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm B] at q
    change _ ≤ B^(h+1)
    rw [Nat.pow_succ]; omega

def maxSize (k : Nat) : Nat := (branching k)^(3*(k+1))

theorem maxSize_bound (X : Tree) {k} (q : g X ≤ k) : X.n+1 ≤ maxSize k := by
  have a : X.total ≤ card X (cone X 0) := by
    rw [← count_all X.total]
    exact count_mono (fun i hi _ =>
      ⟨Nat.zero_le _,Nat.le_of_lt_succ hi,X.root _ (Nat.le_of_lt_succ hi)⟩)
  have b := cone_total X (3*(g X+1)) 0 (Nat.zero_le _) (by omega)
  exact Nat.le_trans a (Nat.le_trans b (Nat.le_trans
    (Nat.pow_le_pow_left (show branching (g X) ≤ branching k by unfold branching; omega) _)
    (Nat.pow_le_pow_right (by unfold branching; omega) (by omega))))
end Tree3

-- Tree3.Abundance
namespace Tree3
namespace Coding

def digits (b : Nat) (u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => b * digits b u m + u m

theorem digits_lt {b m u} (bd : ∀ i, i < m → u i < b) : digits b u m < b^m := by
  induction m with
  | zero => simp [digits]
  | succ m ih =>
    rw [digits,Nat.pow_succ,Nat.mul_comm (b^m)]
    exact pack_lt (ih (fun i hi => bd i (by omega))) (bd m (by omega))

theorem digits_eq {b m u v} (a : ∀ i, i < m → u i < b) (c : ∀ i, i < m → v i < b)
    (e : digits b u m = digits b v m) : ∀ i, i < m → u i = v i := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    rw [digits,digits] at e
    obtain ⟨l,r⟩ := pack_eq (a m (by omega)) (c m (by omega)) e
    intro i hi
    by_cases p : i = m
    · exact p.symm ▸ r
    exact ih (fun j hj => a j (by omega)) (fun j hj => c j (by omega)) l i (by omega)

def row (X : Tree) (i j : Nat) := if i ≤ X.n ∧ j ≤ X.n then X.meet i j else 0
def tint (X : Tree) (i : Nat) := (X.col i).val
def B (m : Nat) := m+3
def A (m : Nat) := (B m)^m
def limit (m : Nat) := B m * (A m * ((A m)^m))
def rows (m : Nat) (X : Tree) (i : Nat) := digits (B m) (row X i) m
def code (m : Nat) (X : Tree) := B m *
    (A m * digits (A m) (rows m X) m + digits (B m) (tint X) m) + X.n

variable {X Y : Tree} {m : Nat}

theorem row_bd (a : X.n < m) (i j : Nat) (_ : j < m) : row X i j < B m := by
  unfold row B
  split
  · rename_i h; have := X.bound h.1 h.2; omega
  · omega

theorem tint_bd (m : Nat) (X : Tree) (i : Nat) (_ : i < m) : tint X i < B m := by
  unfold tint B; have := (X.col i).isLt; omega

theorem rows_bd (a : X.n < m) (i : Nat) (_ : i < m) : rows m X i < A m :=
  digits_lt (row_bd a i)

theorem code_lt (a : X.n < m) : code m X < limit m :=
  pack_lt (pack_lt (digits_lt (rows_bd a)) (digits_lt (tint_bd m X))) (by unfold B; omega)

theorem code_emb (a : X.n < m) (b : Y.n < m) (e : code m X = code m Y) : X ≼ Y := by
  obtain ⟨r,n⟩ := pack_eq (show X.n < B m by unfold B; omega)
    (show Y.n < B m by unfold B; omega) e
  obtain ⟨tab,col⟩ := pack_eq (digits_lt (tint_bd m X)) (digits_lt (tint_bd m Y)) r
  refine ⟨id,fun i hi => Nat.le_trans hi (Nat.le_of_eq n),fun _ _ _ _ h => h,?_,?_⟩
  · intro i hi
    exact Fin.ext (digits_eq (tint_bd m X) (tint_bd m Y) col i (by omega)).symm
  · intro i j hi hj
    have t := digits_eq (rows_bd a) (rows_bd b) tab i (by omega)
    have q := digits_eq (row_bd a i) (row_bd b i) t j (by omega)
    simpa [row,hi,hj,show i ≤ Y.n by omega,show j ≤ Y.n by omega] using q.symm

theorem many {h k} (r : Rich h k) : tower (h-1) < limit (maxSize k) := by
  obtain ⟨n,f,lo,ok,uniq⟩ := r
  have a : ∀ i, i < n → (f i).n < maxSize k :=
    fun i hi => maxSize_bound _ (ok i hi).2.1
  exact Nat.lt_of_lt_of_le lo (pigeon (fun i => code (maxSize k) (f i))
    (fun i hi => code_lt (a i hi)) (fun i j hi hj e =>
      uniq i j hi hj ⟨code_emb (a i hi) (a j hj) e,code_emb (a j hj) (a i hi) e.symm⟩))
end Coding
end Tree3

-- Tree3.ScaleBound
namespace Tree3
namespace Coding
variable {x y n : Nat}

theorem liftTower (a : x ≤ tower n) {j} (b : n ≤ j) : x ≤ tower j :=
  Nat.le_trans a (tower_mono b)

theorem sum2 (a : x ≤ tower n) (b : y ≤ tower n) : x+y ≤ tower (n+2) := by
  have q := exponential (tower n)
  calc
    x+y ≤ 2^(tower n)+2^(tower n) := Nat.add_le_add (by omega) (by omega)
    _ = 2^(tower n+1) := by rw [Nat.pow_succ]; omega
    _ ≤ 2^(2^(tower n)) := Nat.pow_le_pow_right (by decide) q
    _ = tower (n+2) := rfl

theorem mul3 (a : x ≤ tower n) (b : y ≤ tower n) : x*y ≤ tower (n+3) := by
  calc
    x*y ≤ 2^x*2^y := Nat.mul_le_mul (Nat.le_of_lt (exponential x)) (Nat.le_of_lt (exponential y))
    _ = 2^(x+y) := (Nat.pow_add _ _ _).symm
    _ ≤ 2^(tower (n+2)) := Nat.pow_le_pow_right (by decide) (sum2 a b)
    _ = tower (n+3) := rfl

theorem pow4 (a : x ≤ tower n) (b : y ≤ tower n) : x^y ≤ tower (n+4) := by
  calc
    x^y ≤ (2^x)^y := Nat.pow_le_pow_left (Nat.le_of_lt (exponential x)) _
    _ = 2^(x*y) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2^(tower (n+3)) := Nat.pow_le_pow_right (by decide) (mul3 a b)
    _ = tower (n+4) := rfl

theorem cost {k} (a : k ≤ tower n) : limit (maxSize k) ≤ tower (n+27) := by
  have s := sum2 a (show 1 ≤ tower n from Nat.le_trans (by omega) (tower_ge n))
  have t := mul3 (show 3 ≤ tower (n+2) from Nat.le_trans (by omega) (tower_ge _)) s
  have u : branching k ≤ tower (n+7) :=
    sum2 t (Nat.le_trans (by omega) (tower_ge _))
  have m : maxSize k ≤ tower (n+11) := pow4 u (liftTower t (by omega))
  have b : B (maxSize k) ≤ tower (n+13) :=
    sum2 m (Nat.le_trans (by omega) (tower_ge _))
  have f : A (maxSize k) ≤ tower (n+17) := pow4 b (liftTower m (by omega))
  have g := pow4 f (liftTower m (by omega))
  have h := mul3 (n:=n+21) (liftTower f (by omega)) g
  exact mul3 (n:=n+24) (liftTower b (by omega)) h
end Coding

theorem rich_lower {h k} (hh : 65 ≤ h) (r : Rich h k) : tower (h-35) < k := by
  apply Nat.lt_of_not_ge
  intro a
  have b := Coding.liftTower (Coding.cost a) (show h-35+27 ≤ h-1 by omega)
  exact Nat.not_le_of_gt (Coding.many r) b

theorem huge_peak {s N} (a : Longest s N) : ∃ r : Shape, ∃ k, tower 30 < k ∧ r.Peak s N k := by
  obtain ⟨r,k,_,p,q⟩ := peak_exists a
  obtain ⟨h,hh,t,_⟩ := scale a q
  exact ⟨r,k,Nat.lt_of_le_of_lt (tower_mono (by omega : 30 ≤ h-35)) (rich_lower hh t),p⟩

/-- Sufficient local edit statement using just a numerical lower bound. -/
def EditLemma : Prop := ∀ h k, 65 ≤ h → tower (h-35) < k → Nonempty (Geometry h k)

theorem EditLemma.estimates (e : EditLemma) : GeometryLemma :=
  fun h k hh _ r => e h k hh (rich_lower hh r)
end Tree3

-- Tree3.Interfaces
/-!
These two sufficient conditions are standalone tree problems. Neither
mentions a longest sequence, a proposed parity, or the mixed-star case.
-/
namespace Tree3
set_option exponentiation.threshold 70000

/-- Two forbidden monochromatic trees and a forbidden ordered pair of colours. -/
structure Restrictions (t : Nat) where
  b : Colour
  c : Colour
  diff : b ≠ c
  pair : Tree
  pair_size : pair.n = 1
  palette : ∀ i, i ≤ pair.n → pair.col i = b ∨ pair.col i = c
  B : Tree
  C : Tree
  colB : Pure b B
  colC : Pure c C
  sizeB : 0 < B.n ∧ B.n < t
  sizeC : 0 < C.n ∧ C.n < t

def Restrictions.allowed {t} (R : Restrictions t) (X : Tree) : Prop :=
  (∀ i, i ≤ X.n → X.col i = R.b ∨ X.col i = R.c) ∧
  ¬ R.pair ≼ X ∧ ¬ R.B ≼ X ∧ ¬ R.C ≼ X

def MarkerLemma : Prop :=
  ∀ t, 3 ≤ t → ∀ (R : Restrictions t) (z : Colour),
    ∃ F : Tree → Tree,
      (∀ X, R.allowed X → Pure z (F X) ∧ (F X).n+1 ≤ 4*t^3*(X.n+1)) ∧
      ∀ X Y, R.allowed X → R.allowed Y → F X ≼ F Y → X ≼ Y

/-- At most polynomially many distinct small non-pure subtrees, measured
by the maximum length of a bad list with the indicated uniform size bound. -/
def Rare (z : Colour) (t : Nat) (X : Tree) : Prop :=
  ∀ (s : Seq) (l : Nat), (∀ j, j < l → (s j).n < t ∧ ¬Pure z (s j) ∧ s j ≼ X) →
    (∀ i j, i < j → j < l → ¬s i ≼ s j) → l < t^7

def Tag := Nat → Bool
def Recordable (z : Colour) (t : Nat) (R : Restrictions t) (X : Tree) : Prop :=
  R.allowed X ∧ ¬Pure z X ∧ Rare z t X

def RecordLemma : Prop :=
  ∀ t, 2^512 ≤ t → ∀ (R : Restrictions t) (z : Colour), z = R.b ∨ z = R.c →
    ∃ (w : Nat) (bits : Tree → Tag) (num : Tree → Profile),
      4*w+1 ≤ t ∧
      (∀ X, Recordable z t R X → weight (num X) w ≤ X.n+1) ∧
      ∀ X Y, Recordable z t R X → Recordable z t R Y →
        (∀ i, i < w → bits X i = bits Y i) →
        (∀ i, i < w → num X i ≤ num Y i) → X ≼ Y

variable {s : Seq} {N k t : Nat} {r : Shape} {z : Colour}
theorem three_colours {a b c x : Colour}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ax : a ≠ x) :
    x = b ∨ x = c := by
  simp only [Fin.ext_iff,ne_eq] at *
  omega

theorem Mixed.restrictions (m : Mixed s N k r) (start : Start s k r z t) :
    ∃ R : Restrictions t, (z = R.b ∨ z = R.c) ∧
        ∀ i, t ≤ i → i < N → R.allowed (s i) := by
  have tk := start.inside
  have t3 := start.three
  have kn := m.peak_info.1
  have cols : ∀ j, 0 < j → j < N → ∀ i, i ≤ (s j).n →
      (s j).col i = r.root ∨ (s j).col i = r.leaf :=
    fun j a b i c => three_colours (m.not_first _ (Or.inl rfl))
      (m.not_first _ (Or.inr rfl)) m.diff (first_removed m.longest.1 a b i c)
  have pair : (s 1).n = 1 := by
    have h := m.longest.1.bound 1 (by omega)
    by_cases e : (s 1).n = 0
    · apply False.elim
      apply m.peak_info.2.2.2 1 (by omega)
      apply (single_iff e).2
      rcases cols 1 (by omega) (by omega) 0 (Nat.zero_le _) with l|l
      · exact ⟨0, Nat.zero_le _,l⟩
      · exact ⟨1, m.positive,l⟩
    · omega
  obtain ⟨i,hi,ci⟩ := start.other _ (Or.inl rfl)
  obtain ⟨j,hj,cj⟩ := start.other _ (Or.inr rfl)
  have bi := (m.pure_before_peak (Or.inl rfl) ci).resolve_right (by omega)
  have bj := (m.pure_before_peak (Or.inr rfl) cj).resolve_right (by omega)
  have si := m.longest.1.bound i (by omega)
  have sj := m.longest.1.bound j (by omega)
  refine ⟨⟨r.root,r.leaf,m.diff,s 1,pair,cols 1 (by omega) (by omega),
      s i,s j,ci,cj,⟨bi.1,by omega⟩,⟨bj.1,by omega⟩⟩,start.used,?_⟩
  intro l tl ln
  exact ⟨cols l (by omega) ln,m.longest.1.bad 1 l (by omega) ln,
    m.longest.1.bad i l (by omega) ln,m.longest.1.bad j l (by omega) ln⟩

theorem Mixed.sparse_bound {M} (m : Mixed s N k r) (start : Start s k r z t)
    (cap : Capacity z M) (small : M < t-1+t^7) {i} (ti : t ≤ i) (hi : i < N) :
    Rare z t (s i) := by
  intro u l sz bad
  have base := m.longest.1.cut (show t-1 ≤ N by omega)
  have g : Good (splice s (t-1) u) (t-1+l) := by
    refine base.append ?_ bad ?_
    · intro j hj; have := (sz j hj).1; omega
    · intro j a hj ha e
      exact m.longest.1.bad j _ (by omega) hi (e.trans (sz a ha).2.2)
  have sup : Supply z (t-1+l) := by
    refine ⟨_,g,?_⟩
    intro j hj
    unfold splice
    split
    · exact start.fresh _ (by omega)
    · exact (sz _ (by omega)).2.1
  have := cap.2 _ sup
  omega

theorem MarkerLemma.encoder (mark : MarkerLemma) (m : Mixed s N k r)
    (c : Start s k r z t) : Nonempty (Encoder s N t z (4*t^3)) := by
  obtain ⟨R,_,ok⟩ := m.restrictions c
  obtain ⟨F,sz,emb⟩ := mark t c.three R z
  exact ⟨⟨F,fun i a b => (sz _ (ok i a b)).1,fun i a b => (sz _ (ok i a b)).2,
    fun i j a b d => emb _ _ (ok i a (by omega)) (ok j (by omega) d)⟩⟩

end Tree3

-- Tree3.Records
namespace Tree3
set_option exponentiation.threshold 70000
def triple (b : Tag) (v : Profile) : Profile := fun i =>
  if i%3 = 0 then (if b (i/3) then 1 else 0)
  else if i%3 = 1 then (if b (i/3) then 0 else 1)
  else v (i/3)

theorem triple0 (b v i) : triple b v (3*i) = if b i then 1 else 0 := by
  unfold triple
  rw [Nat.mul_comm 3 i,Nat.mul_div_cancel _ (by decide)]
  simp

theorem triple1 (b v i) : triple b v (3*i+1) = if b i then 0 else 1 := by
  unfold triple
  rw [Nat.mul_add_div (by decide),Nat.mul_add_mod]
  simp

theorem triple2 (b v i) : triple b v (3*i+2) = v i := by
  unfold triple
  rw [Nat.mul_add_div (by decide),Nat.mul_add_mod]
  simp

theorem triple_weight (b v w) : weight (triple b v) (3*w) = w + weight v w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [Nat.mul_succ,weight,weight,weight,triple2,triple1,triple0,ih,weight]
    cases b w <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem triple_compare {b c v u w}
    (h : ∀ i, i < 3*w → triple b v i ≤ triple c u i) :
    (∀ i, i < w → b i = c i) ∧ ∀ i, i < w → v i ≤ u i := by
  constructor
  · intro i hi
    have x := h (3*i) (by omega)
    have y := h (3*i+1) (by omega)
    rw [triple0,triple0] at x
    rw [triple1,triple1] at y
    cases a : b i <;> cases d : c i <;> simp_all
  · intro i hi
    have x := h (3*i+2) (by omega)
    rwa [triple2,triple2] at x

theorem RecordLemma.records (recL : RecordLemma) {s N k r z t m}
    (mix : Mixed s N k r) (start : Start s k r z t)
    (cap : Capacity z m) (big : 2^512 ≤ t) (small : m < t-1+t^7) :
    Nonempty (SparseRecord s N t z) := by
  obtain ⟨R,used,ok⟩ := mix.restrictions start
  obtain ⟨w,bits,num,space,cost,restore⟩ := recL t big R z used
  have reg : ∀ i, t ≤ i → i < N → ¬ Pure z (s i) → Recordable z t R (s i) :=
    fun i a b c => ⟨ok i a b,c,mix.sparse_bound start cap small a b⟩
  refine ⟨⟨3*w,fun X => triple (bits X) (num X),?_,by omega,?_⟩⟩
  · intro i a b c
    have e := cost _ (reg i a b c)
    rw [triple_weight]; omega
  · intro i j ti ij jN hi hj le
    have p := triple_compare le
    exact restore _ _ (reg i ti (by omega) hi) (reg j (by omega) jN hj) p.1 p.2
end Tree3

-- Tree3.Reduction
/-!
This reduction isolates the three propositions proved below in the modules
Marker, RecordProof and Edits.
-/
namespace Tree3
set_option exponentiation.threshold 70000

def Top (s : Seq) (N k : Nat) (r : Shape) : Prop :=
  0 < k ∧ r.Peak s N k ∧ ∀ i, i < N → g (s i) ≤ k

theorem exclude_mixed (markers : MarkerLemma) (records : RecordLemma)
    {s N k r} (mix : Mixed s N k r) : False := by
  obtain ⟨z,t,start⟩ := mix.start
  obtain ⟨m,cap⟩ := capacity_exists mix.longest z
  by_cases b : t-1+t^7 ≤ m
  · obtain ⟨enc⟩ := markers.encoder mix start
    exact dense_impossible mix.longest start.three cap.1 b enc
  · have big : 2^512 ≤ t := Nat.le_of_not_lt (fun ht =>
      b (Nat.le_trans (Grid.enough ht) (cap.2 _ (Grid.huge z))))
    obtain ⟨recS⟩ := records.records mix start cap big (Nat.lt_of_not_le b)
    exact mix.sparse_impossible start cap (Nat.le_trans (by decide : 32 ≤ 2^512) big) recS

def MaxVertices (s : Seq) (N M : Nat) : Prop :=
  (∀ i, i < N → (s i).n + 1 ≤ M) ∧ ∃ i, i < N ∧ (s i).n + 1 = M

/-- This conditional last-block result has no global estimates as hypotheses. -/
theorem terminal_formula {s N k r} (h : Longest s N) (top : Top s N k r)
    (clean : ∀ i, ¬r.Exception s k N i) :
    MaxVertices s N (k+1) ∧ N = 2*k+1+r.delta := by
  obtain ⟨kn,e,f,_⟩ := r.at_peak h top.1 top.2.1
  have a : k ≤ (s k).n := e.size
  have b : (s k).n ≤ k := f.size
  refine ⟨⟨?_,k,kn,by omega⟩,r.exact_length h top.1 top.2.1 clean⟩
  intro i hi
  by_cases ik : i < k
  · have := h.1.bound i hi; omega
  have v : s i ≼ r.tree k := Classical.byContradiction (fun no =>
    clean i ⟨by omega,hi,no⟩)
  have : (s i).n ≤ k := v.size
  omega

/-- Combining the three structural statements gives the exact length formula. -/
theorem length_reduction (bounds : GeometryLemma) (markers : MarkerLemma)
    (records : RecordLemma) {s N} (h : Longest s N) :
    ∃ M, MaxVertices s N M ∧ N = 2*M-1 := by
  obtain ⟨r,k,hk,p,q⟩ := peak_exists h
  have top : Top s N k r := ⟨hk,p,q⟩
  obtain ⟨level,hl,rich,ok⟩ := scale h q
  obtain ⟨geo⟩ := bounds level k hl hk rich
  obtain ⟨b⟩ := geo.localize h.1 ok r
  have clean := Shape.no_exceptions h hk p q b
  obtain ⟨max,eq⟩ := terminal_formula h top clean
  have same : r.root = r.leaf := Classical.byContradiction (fun ne =>
    exclude_mixed markers records ⟨h,hk,p,clean,ne⟩)
  have d : r.delta = 0 := if_pos same
  exact ⟨k+1,max,by omega⟩

def ParityGoal : Prop := ∀ N : Nat, IsTREE3 N → N % 2 = 1

theorem parity_reduction (bounds : GeometryLemma) (markers : MarkerLemma)
    (records : RecordLemma) : ParityGoal := by
  rintro N ⟨s,h⟩
  obtain ⟨M,_,eq⟩ := length_reduction bounds markers records h
  have four := h.2 _ _ demo_ok
  omega

/-- Contrapositive audit. An even maximum would refute at least one
of the three structural statements above. -/
theorem even_obstruction {N} (x : IsTREE3 N) (e : N%2 = 0) :
    ¬GeometryLemma ∨ ¬MarkerLemma ∨ ¬RecordLemma := by
  by_cases a : GeometryLemma
  · by_cases b : MarkerLemma
    · exact Or.inr (Or.inr (fun c => by
        have := parity_reduction a b c N x
        omega))
    · exact Or.inr (Or.inl b)
  · exact Or.inl a

theorem parity_from_edits (edits : EditLemma) (markers : MarkerLemma)
    (records : RecordLemma) : ParityGoal :=
  parity_reduction edits.estimates markers records

end Tree3

-- Tree3.Criteria
/-!
These criteria use none of EditLemma, GeometryLemma, MarkerLemma or RecordLemma.
-/
namespace Tree3
variable {s : Seq} {N k : Nat} {r : Shape}

theorem parity_criterion (a : Longest s N) (hk : 0 < k) (p : r.Peak s N k) :
    N % 2 = 1 ↔ count N (r.Exception s k N) % 2 = r.delta := by
  have eq := r.exception_count a hk p
  unfold Shape.delta at *
  by_cases h : r.root = r.leaf <;> simp only [h, ↓reduceIte] at eq ⊢ <;> omega

/-- A largest term containing a basic tree of its full size forces the exact length. -/
theorem largest_basic (a : Longest s N) (h : MaxVertices s N (k+1))
    (hit : ∃ i, i < N ∧ r.tree k ≼ s i) :
    N = 2*k+1+r.delta := by
  have b : ∀ j, j < N → (s j).n ≤ k := fun j hj => Nat.le_of_succ_le_succ (h.1 j hj)
  have large : 0 < k := by
    obtain ⟨_,m,hm,⟨⟨i,hi,e⟩,_⟩,_⟩ := peak_exists a
    have u : m ≤ (s i).n := e.size
    exact Nat.lt_of_lt_of_le hm (Nat.le_trans u (b i hi))
  have p : r.Peak s N k := by
    refine ⟨hit,?_⟩
    intro j hj e
    have : k+1 ≤ (s j).n := e.size
    have := b j hj
    omega
  have m := r.half_small a large p
  have c : count N (r.Exception s k N) ≤
      count N (fun i => r.Exception s k N i ∧ (s i).n ≤ k) :=
    count_mono (fun i hi q => ⟨q,b i hi⟩)
  have := r.exception_count a large p
  omega

theorem odd_of_largest_monochrome_basic (a : Longest s N) (h : MaxVertices s N (k+1))
    (hit : ∃ i, i < N ∧ r.tree k ≼ s i) (mono : r.root = r.leaf) :
    N = 2*(k+1)-1 ∧ N%2 = 1 := by
  have e := largest_basic a h hit
  have : r.delta = 0 := if_pos mono
  omega

/-- An even length with a monochromatic peak requires a strict majority
of the exceptions to exceed the vertex count of that peak. -/
theorem even_majority (a : Longest s N) (hk : 0 < k) (p : r.Peak s N k)
    (mono : r.root = r.leaf) (e : N % 2 = 0) :
    count N (r.Exception s k N) <
    2*count N (fun i => r.Exception s k N i ∧ k < (s i).n) := by
  have d : r.delta = 0 := if_pos mono
  have q := r.exception_count a hk p
  have b := r.half_small a hk p
  have f := count_split N (r.Exception s k N) (fun i => (s i).n ≤ k)
  simp only [Nat.not_le] at f
  omega
end Tree3

-- Tree3.Layout
namespace Tree3
namespace Rose
open Classical
def total : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _+1, f => f 0 + total (fun i => f i.succ)

variable {n m : Nat}

theorem total_le {u v : Fin n → Nat} (h : ∀ i, u i ≤ v i) : total u ≤ total v := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

theorem total_mul (k) (u : Fin n → Nat) : total (fun i => k * u i) = k * total u := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,total,ih,Nat.mul_add]

theorem total_const (n k) : total (fun _ : Fin n => k) = n*k := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Nat.succ_mul,Nat.add_comm]

theorem total_at (u : Fin n → Nat) (i) : u i ≤ total u := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [total]; cases i using Fin.cases with
    | zero => omega
    | succ j => exact Nat.le_trans (ih (fun i => u i.succ) j) (Nat.le_add_left _ _)

/-- A partition of the positive indices into the branches of a node. -/
structure Slots (A : Fin n → Tree) (N : Nat) (p : Fin n → Nat → Nat) : Prop where
  pos : ∀ i x, x ≤ (A i).n → 0 < p i x
  bd : ∀ i x, x ≤ (A i).n → p i x ≤ N
  separate : ∀ i j x y, x ≤ (A i).n → y ≤ (A j).n → p i x = p j y → i = j ∧ x = y
  cover : ∀ x, 0 < x → x ≤ N → ∃ i a, a ≤ (A i).n ∧ p i a = x

def span (A : Fin n → Tree) := total (fun i => (A i).total)

theorem slots_exist (A : Fin n → Tree) : ∃ p, Slots A (span A) p ∧
    ∀ i x y, x ≤ y → p i x ≤ p i y := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩,
      fun i => Fin.elim0 i⟩
    intro x a b; change x ≤ 0 at b; omega
  | succ n ih =>
    let B := fun i : Fin n => A i.succ
    obtain ⟨q,h,inc⟩ := ih B
    let l := (A 0).n+1
    let p : Fin (n+1) → Nat → Nat := Fin.cases Nat.succ (fun i x => l + q i x)
    have s : span A = l + span B := rfl
    have e (i : Fin n) (x) : p i.succ x = l + q i x := rfl
    have d (x) : p 0 x = x+1 := rfl
    refine ⟨p,⟨?_,?_,?_,?_⟩,?_⟩
    · intro i x hx; cases i using Fin.cases with
      | zero => rw [d]; omega
      | succ i => rw [e]; unfold l; omega
    · intro i x hx; rw [s]; cases i using Fin.cases with
      | zero => rw [d]; unfold l; omega
      | succ i => rw [e]; exact Nat.add_le_add_left (h.bd i x hx) _
    · intro i j x y a b eq
      cases i using Fin.cases <;> cases j using Fin.cases
      · rw [d,d] at eq; exact ⟨rfl,by omega⟩
      · rename_i j; rw [d,e] at eq; have := h.pos j y b; unfold l at eq; omega
      · rename_i i; rw [e,d] at eq; have := h.pos i x a; unfold l at eq; omega
      · rename_i i j; rw [e,e] at eq
        obtain ⟨u,v⟩ := h.separate i j x y a b (by omega)
        exact ⟨congrArg Fin.succ u,v⟩
    · intro x a b; rw [s] at b
      by_cases u : x ≤ l
      · exact ⟨0,x-1,by unfold l at u; omega,by rw [d]; omega⟩
      obtain ⟨i,y,t,r⟩ := h.cover (x-l) (by omega) (by omega)
      exact ⟨i.succ,y,t,by rw [e,r]; omega⟩
    · intro i x y a; cases i using Fin.cases with
      | zero => rw [d,d]; omega
      | succ i => rw [e,e]; exact Nat.add_le_add_left (inc i x y a) _

variable {X Y : Tree} {A : Fin n → Tree} {p : Fin n → Nat → Nat} {N : Nat}

theorem Slots.le {q M} (a : Slots A N p) (b : Slots A M q) : N ≤ M := by
  have f : ∀ i, ∃ j, i < N → j < M ∧
      ∃ k x, x ≤ (A k).n ∧ p k x = i+1 ∧ q k x = j+1 := by
    intro i
    by_cases hi : i < N
    · obtain ⟨k,x,h,e⟩ := a.cover (i+1) (by omega) hi
      have := b.bd k x h
      have := b.pos k x h
      exact ⟨q k x-1,fun _ => ⟨by omega,k,x,h,e,by omega⟩⟩
    · exact ⟨0,fun c => False.elim (hi c)⟩
  apply pigeon (fun i => choose (f i)) (fun i hi => (choose_spec (f i) hi).1)
  intro i j hi hj eq
  obtain ⟨k,x,h,e,r⟩ := (choose_spec (f i) hi).2
  obtain ⟨l,y,g,d,s⟩ := (choose_spec (f j) hj).2
  obtain ⟨rfl,rfl⟩ := b.separate k l x y h g (by omega)
  omega

theorem Slots.size (a : Slots A N p) : N = span A := by
  obtain ⟨_,b,_⟩ := slots_exist A
  exact Nat.le_antisymm (a.le b) (b.le a)

structure Split (X : Tree) (A : Fin n → Tree) (p : Fin n → Nat → Nat)
    : Prop extends Slots A X.n p where
  col : ∀ i x, x ≤ (A i).n → X.col (p i x) = (A i).col x
  inside : ∀ i x y, x ≤ (A i).n → y ≤ (A i).n →
    X.meet (p i x) (p i y) = p i ((A i).meet x y)
  across : ∀ i j x y, x ≤ (A i).n → y ≤ (A j).n → i ≠ j →
    X.meet (p i x) (p j y) = 0
end Rose
end Tree3

-- Tree3.Cone
namespace Tree3.Rose
open Classical
variable {X : Tree}

theorem cone_rep {v} (hv : v ≤ X.n) :
    ∃ (Y : Tree) (u : Nat → Nat),
      (∀ i, i ≤ Y.n → Anc X v (u i)) ∧
      (∀ x, Anc X v x → ∃ i, i ≤ Y.n ∧ u i = x) ∧
      (∀ i j, i ≤ Y.n → j ≤ Y.n → u i = u j → i = j) ∧
      (∀ i, i ≤ Y.n → X.col (u i) = Y.col i) ∧
      ∀ i j, i ≤ Y.n → j ≤ Y.n → X.meet (u i) (u j) = u (Y.meet i j) := by
  let P := Anc X v
  have pos : 0 < count X.total P := count_pos (Nat.lt_succ_of_le hv) (Anc.refl hv)
  let l := count X.total P - 1
  have num : count X.total P = l+1 := by unfold l; omega

  let u := atIdx X.total P
  have inU : ∀ i, i ≤ l → P (u i) :=
    fun i hi => (idx_spec (P:=P) (n:=X.total) (i:=i) (by omega)).2
  have ub := fun i hi => (inU i hi).2.1
  have chooseIdx : ∀ x, ∃ i, P x → i ≤ l ∧ u i = x := by
    intro x
    by_cases h : P x
    · obtain ⟨i,b,e⟩ := idx_onto (n:=X.total) (Nat.lt_succ_of_le (h.2.1)) h
      exact ⟨i,fun _ => ⟨by omega,e⟩⟩
    · exact ⟨0,fun t => False.elim (h t)⟩
  let f := fun x => choose (chooseIdx x)
  have fb : ∀ i, P i → f i ≤ l := fun i h => (choose_spec (chooseIdx i) h).1
  have inv : ∀ i, P i → u (f i) = i := fun i h => (choose_spec (chooseIdx i) h).2
  have ui : ∀ i j, i ≤ l → j ≤ l → u i = u j → i = j :=
    fun i j a b => idx_inj (n:=X.total) (P:=P) (by omega) (by omega)
  have um : ∀ i j, i ≤ l → j ≤ l → u i ≤ u j → i ≤ j := by
    intro i j _ _ h
    apply Nat.le_of_not_lt
    intro e
    exact Nat.not_lt_of_ge h (idx_strict (P:=P) (n:=X.total) e (by omega))
  have fz := Nat.eq_zero_of_le_zero
    (um (f v) 0 (fb _ (Anc.refl hv)) (Nat.zero_le _) (by
      rw [inv v (Anc.refl hv)]; exact (inU 0 (Nat.zero_le _)).le))
  have uz : u 0 = v := by simpa [fz] using inv v (Anc.refl hv)
  let M := fun i j => f (X.meet (u i) (u j))
  have mb := fun i j a b => fb _ (Anc.meet (inU i a) (inU j b))
  have mm : ∀ i j, i ≤ l → j ≤ l → u (M i j) = X.meet (u i) (u j) :=
    fun i j a b => inv _ (Anc.meet (inU i a) (inU j b))
  let Y : Tree := {
    n := l
    col := fun i => X.col (u i)
    meet := M
    root := by
      intro i a; unfold M; rw [uz,(inU i a).2.2,fz]
    idem := by
      intro i a; apply ui _ _ (mb i i a a) a; rw [mm i i a a,X.idem _ (ub i a)]
    comm := by
      intro i j a b; unfold M; rw [X.comm _ _ (ub i a) (ub j b)]
    below := by
      intro i j a b; apply um _ _ (mb i j a b) a
      rw [mm i j a b]; exact X.below _ _ (ub i a) (ub j b)
    assoc := by
      intro i j v a b d
      change f (X.meet (u (M i j)) (u v)) = f (X.meet (u i) (u (M j v)))
      rw [mm i j a b,mm j v b d,X.assoc _ _ _ (ub i a) (ub j b) (ub v d)]
    chain := by
      intro i j v a b d e g
      have e' := mm i v a d
      have g' := mm j v b d
      rw [e] at e'
      rw [g] at g'
      rcases X.chain _ _ _ (ub i a) (ub j b) (ub v d) e'.symm g'.symm with x|x
      · exact Or.inl (ui _ _ (mb _ _ a b) a ((mm _ _ a b).trans x))
      · exact Or.inr (ui _ _ (mb _ _ a b) b ((mm _ _ a b).trans x)) }
  exact ⟨Y,u,inU,fun x h => ⟨f x,fb _ h,inv _ h⟩,ui,fun _ _ => rfl,
    fun i j a b => (mm i j a b).symm⟩


theorem cross_zero {i j x y} (a : Child X 0 i) (b : Child X 0 j)
    (u : Anc X i x) (v : Anc X j y) (ne : i ≠ j) : X.meet x y = 0 := by
  have l := meet_left u.2.1 v.2.1
  have r := meet_left (X:=X) v.2.1 u.2.1
  rw [X.comm _ _ v.2.1 u.2.1] at r
  let w := X.meet x y
  have comp : ∀ {i x}, Child X 0 i → Anc X i x → Anc X w x → w ≠ 0 → Anc X i w := by
    intro k z c d e f
    rcases X.chain k w z d.1 e.1 e.2.1 d.2.2 e.2.2 with t|t
    · exact ⟨d.1,e.1,t⟩
    · have := (c.2.2 w ⟨Nat.zero_le _,e.1,X.root _ e.1⟩ ⟨e.1,d.1,(X.comm _ _ e.1 d.1).trans t⟩).resolve_left f
      rw [this]; exact Anc.refl d.1
  apply byContradiction
  intro no
  have h := comp a u l no
  have g := comp b v r no
  have z := sibling_meet a b ne
  have t := X.chain _ _ _ h.1 g.1 h.2.1 h.2.2 g.2.2
  exact t.elim (fun e => a.2.1 (z.symm.trans e)) (fun e => b.2.1 (z.symm.trans e))

theorem decompose (X : Tree) : ∃ n, ∃ A : Fin n → Tree, ∃ p, Split X A p := by
  let n := card X (Child X 0)
  let f := fun i : Fin n => atIdx X.total (Child X 0) i.val
  have hf : ∀ i, Child X 0 (f i) := fun i =>
    (idx_spec (n:=X.total) (P:=Child X 0) i.isLt).2
  let get := fun i => cone_rep (hf i).1.2.1
  let A := fun i => choose (get i)
  let p := fun i => choose (choose_spec (get i))
  have h := fun i => choose_spec (choose_spec (get i))
  have cross : ∀ i j x y, x ≤ (A i).n → y ≤ (A j).n → i ≠ j →
      X.meet (p i x) (p j y) = 0 := by
    intro i j x y a b ne
    exact cross_zero (hf i) (hf j) ((h i).1 x a) ((h j).1 y b)
      (fun e => ne (Fin.ext (idx_inj (n:=X.total) (P:=Child X 0) i.isLt j.isLt e)))
  have pos : ∀ i x, x ≤ (A i).n → 0 < p i x := by
    intro i x a
    have u : f i ≤ p i x := ((h i).1 x a).le
    have := (hf i).2.1; omega
  have bd : ∀ i x, x ≤ (A i).n → p i x ≤ X.n := fun i x a => ((h i).1 x a).2.1
  refine ⟨n,A,p,⟨⟨pos,bd,?_,?_⟩,fun i => (h i).2.2.2.1,fun i => (h i).2.2.2.2,cross⟩⟩
  · intro i j x y a b e
    by_cases t : i = j
    · subst j; exact ⟨rfl,(h i).2.2.1 x y a b e⟩
    have u := cross i j x y a b t
    rw [← e,X.idem _ (bd i x a)] at u
    have := pos i x a; omega
  · intro x a b
    obtain ⟨k,c,r⟩ := child_exists (X:=X) (i:=0) (j:=x)
      ⟨Nat.zero_le _,b,X.root x b⟩ (by omega)
    obtain ⟨i,y,e⟩ := idx_onto (n:=X.total) (Nat.lt_succ_of_le c.1.2.1) c
    refine ⟨⟨i,y⟩,(h ⟨i,y⟩).2.1 x ?_⟩
    rw [← e] at r; exact r

end Tree3.Rose

-- Tree3.Join
namespace Tree3.Rose
open Classical
variable {n : Nat} {A : Fin n → Tree} {p : Fin n → Nat → Nat} {N : Nat}
theorem Slots.cases (a : Slots A N p) {P : Nat → Prop} (x) (b : x ≤ N)
    (z : P 0) (t : ∀ i y, y ≤ (A i).n → P (p i y)) : P x := by
  by_cases e : x = 0
  · exact e.symm ▸ z
  obtain ⟨i,y,h,rfl⟩ := a.cover _ (by omega) b
  exact t _ _ h

theorem assemble (c : Colour) (A : Fin n → Tree) :
    ∃ (X : Tree), X.col 0 = c ∧ ∃ p, Split X A p := by
  obtain ⟨p,h,inc⟩ := slots_exist A
  let N := span A
  have pick : ∀ x, ∃ f : Nat → Nat, ∃ d : Colour,
      (x = 0 → d = c ∧ ∀ y, f y = 0) ∧
      ∀ i u, u ≤ (A i).n → p i u = x →
      d = (A i).col u ∧ f 0 = 0 ∧
      ∀ j v, v ≤ (A j).n →
      f (p j v) = if i = j then p i ((A i).meet u v) else 0 := by
    intro x
    by_cases b : 0 < x ∧ x ≤ N
    · obtain ⟨i,u,a,rfl⟩ := h.cover _ b.1 b.2
      have g : ∀ y, ∃ z, (y=0 → z=0) ∧ ∀ j v, v ≤ (A j).n → p j v = y →
          z = if i=j then p i ((A i).meet u v) else 0 := by
        intro y
        by_cases t : 0 < y ∧ y ≤ N
        · obtain ⟨j,v,e,rfl⟩ := h.cover _ t.1 t.2
          refine ⟨if i=j then p i ((A i).meet u v) else 0,fun b => False.elim (by omega),?_⟩
          intro k w hw q; obtain ⟨rfl,rfl⟩ := h.separate _ _ _ _ hw e q; rfl
        · refine ⟨0,fun _ => rfl,?_⟩
          intro j v e q
          subst y; exact False.elim (t ⟨h.pos _ _ e,h.bd _ _ e⟩)
      refine ⟨fun y => choose (g y),(A i).col u,fun e => False.elim (by omega),?_⟩
      intro j v hv r
      obtain ⟨rfl,rfl⟩ := h.separate _ _ _ _ hv a r
      exact ⟨rfl,(choose_spec (g 0)).1 rfl,fun k w hw => (choose_spec (g _)).2 k w hw rfl⟩
    · refine ⟨fun _ => 0,c,fun _ => ⟨rfl,fun _ => rfl⟩,?_⟩
      intro i u a e; subst x; exact False.elim (b ⟨h.pos _ _ a,h.bd _ _ a⟩)
  let M := fun x => choose (pick x)
  let C := fun x => choose (choose_spec (pick x))
  have spec := fun x => choose_spec (choose_spec (pick x))
  have zz : ∀ y, M 0 y = 0 := ((spec 0).1 rfl).2
  have rz : ∀ x, x ≤ N → M x 0 = 0 := by
    intro x b; refine h.cases (P:=fun x => M x 0 = 0) x b (zz _) ?_
    exact fun i u a => ((spec _).2 i u a rfl).2.1
  have inn : ∀ i x y, x ≤ (A i).n → y ≤ (A i).n →
      M (p i x) (p i y) = p i ((A i).meet x y) := by
    intro i x y a b; exact (((spec _).2 i x a rfl).2.2 i y b).trans (if_pos rfl)
  have cr : ∀ i j x y, x ≤ (A i).n → y ≤ (A j).n → i ≠ j →
      M (p i x) (p j y) = 0 := by
    intro i j x y a b ne; exact (((spec _).2 i x a rfl).2.2 j y b).trans (if_neg ne)
  have comm : ∀ x y, x ≤ N → y ≤ N → M x y = M y x := by
    intro x y a b
    refine h.cases (P:=fun x => M x y = M y x) x a ((zz y).trans (rz y b).symm) ?_
    intro i u t
    refine h.cases (P:=fun y => M (p i u) y = M y (p i u)) y b ((rz _ (h.bd _ _ t)).trans (zz _).symm) ?_
    intro j v l
    by_cases e : i=j
    · subst j; rw [inn i _ _ t l,inn i _ _ l t,(A i).comm _ _ t l]
    · rw [cr i j _ _ t l e,cr j i _ _ l t (Ne.symm e)]
  have below : ∀ x y, x ≤ N → y ≤ N → M x y ≤ x := by
    intro x y a b
    refine h.cases (P:=fun x => M x y ≤ x) x a (by dsimp only; rw [zz]; omega) ?_
    intro i u t
    refine h.cases (P:=fun y => M (p i u) y ≤ p i u) y b (by dsimp only; rw [rz _ (h.bd _ _ t)]; omega) ?_
    intro j v l
    by_cases e : i=j
    · subst j; rw [inn i _ _ t l]; exact inc _ _ _ ((A i).below _ _ t l)
    · rw [cr i j _ _ t l e]; omega
  let X : Tree := {
    n := N
    col := C
    meet := M
    root := fun x _ => zz x
    idem := by
      intro x a; refine h.cases (P:=fun x => M x x = x) x a (zz _) ?_
      intro i u b; rw [inn i u u b b,(A i).idem u b]
    comm := comm
    below := below
    assoc := by
      intro x y z a b d
      refine h.cases (P:=fun x => M (M x y) z = M x (M y z)) x a (by dsimp only; rw [zz,zz,zz]) ?_
      intro i u s
      refine h.cases (P:=fun y => M (M (p i u) y) z = M (p i u) (M y z)) y b (by dsimp only; rw [rz _ (h.bd _ _ s),zz,rz _ (h.bd _ _ s)]) ?_
      intro j v t
      have l := h.bd _ _ s
      have r := h.bd _ _ t
      refine h.cases (P:=fun z => M (M (p i u) (p j v)) z = M (p i u) (M (p j v) z)) z d (by dsimp only; rw [rz _ (Nat.le_trans (below _ _ l r) l),rz _ r,rz _ l]) ?_
      intro k w g
      by_cases e : i=j
      · subst j; rw [inn i u v s t]
        by_cases f : i=k
        · subst k; rw [inn i v w t g,inn i _ _ ((A i).bound s t) g,
            inn i _ _ s ((A i).bound t g),(A i).assoc _ _ _ s t g]
        · rw [cr _ _ _ _ ((A i).bound s t) g f,cr _ _ _ _ t g f,rz _ l]
      · rw [cr _ _ _ _ s t e,zz]
        by_cases f : j=k
        · subst k; rw [inn j _ _ t g,cr _ _ _ _ s ((A j).bound t g) e]
        · rw [cr _ _ _ _ t g f,rz _ l]
    chain := by
      intro x y z a b d
      refine h.cases (P:=fun x => M x z = x → M y z = y → M x y = x ∨ M x y = y) x a (fun _ _ => Or.inl (zz _)) ?_
      intro i u s
      refine h.cases (P:=fun y => M (p i u) z = p i u → M y z = y → M (p i u) y = p i u ∨ M (p i u) y = y) y b (fun _ _ => Or.inr (rz _ (h.bd _ _ s))) ?_
      intro j v t
      have pu := h.pos _ _ s
      have pv := h.pos _ _ t
      refine h.cases (P:=fun z => M (p i u) z = p i u → M (p j v) z = p j v → M (p i u) (p j v) = p i u ∨ M (p i u) (p j v) = p j v) z d (by dsimp only; rw [rz _ (h.bd _ _ s)]; omega) ?_
      intro k w g r q
      have ik : i=k := by
        apply byContradiction; intro ne; rw [cr _ _ _ _ s g ne] at r; omega
      have jk : j=k := by
        apply byContradiction; intro ne; rw [cr _ _ _ _ t g ne] at q; omega
      subst i; subst j
      rw [inn k _ _ s g] at r
      rw [inn k _ _ t g] at q
      rw [inn k _ _ s t]
      exact ((A k).chain _ _ _ s t g (h.separate _ _ _ _ ((A k).bound s g) s r).2
        (h.separate _ _ _ _ ((A k).bound t g) t q).2).imp (congrArg (p k)) (congrArg (p k)) }
  exact ⟨X,((spec 0).1 rfl).1,p,h,fun i x a => ((spec _).2 i x a rfl).1,inn,cr⟩
end Tree3.Rose

-- Tree3.Match
namespace Tree3.Rose
open Classical
variable {n m : Nat} {X Y : Tree} {A : Fin n → Tree} {p : Fin n → Nat → Nat}
  {B : Fin m → Tree} {q : Fin m → Nat → Nat}

def Pairs {α : Type} (r : α → α → Prop) (u : Fin n → α) (v : Fin m → α) :=
  ∃ f : Fin n → Fin m, (∀ i j, f i = f j → i=j) ∧ ∀ i, r (u i) (v (f i))

structure Map (X Y : Tree) (f : Nat → Nat) : Prop where
  bd : ∀ i, i ≤ X.n → f i ≤ Y.n
  inj : ∀ i j, i ≤ X.n → j ≤ X.n → f i = f j → i=j
  col : ∀ i, i ≤ X.n → Y.col (f i) = X.col i
  meet : ∀ i j, i ≤ X.n → j ≤ X.n → Y.meet (f i) (f j) = f (X.meet i j)

theorem Map.emb {f} (a : Map X Y f) : X ≼ Y := ⟨f,a.bd,a.inj,a.col,a.meet⟩

theorem Split.sub (s : Split X A p) (i : Fin n) : Map (A i) X (p i) :=
  ⟨s.bd i,fun _ _ a b e => (s.separate _ _ _ _ a b e).2,s.col i,s.inside i⟩

theorem Map.comp {Z f g} (a : Map X Y f) (b : Map Y Z g) : Map X Z (fun i => g (f i)) := by
  refine ⟨fun i h => b.bd _ (a.bd i h),fun i j u v e =>
    a.inj _ _ u v (b.inj _ _ (a.bd i u) (a.bd j v) e),?_,?_⟩
  · intro i h; exact (b.col _ (a.bd i h)).trans (a.col i h)
  · intro i j u v; rw [b.meet _ _ (a.bd i u) (a.bd j v),a.meet _ _ u v]

theorem Split.route (t : Split Y B q) {f} (a : Map X Y f)
    {i u} (hu : u ≤ (B i).n) (e : q i u = f 0) : X ≼ B i := by
  have pos := t.pos i u hu
  have get : ∀ x, ∃ y, x ≤ X.n → y ≤ (B i).n ∧ q i y = f x := by
    intro x
    by_cases b : x ≤ X.n
    · have eq := a.meet 0 x (Nat.zero_le _) b
      rw [X.root _ b,← e] at eq
      have l := Y.below _ _ (a.bd x b) (t.bd _ _ hu)
      rw [Y.comm _ _ (a.bd x b) (t.bd _ _ hu),eq] at l
      obtain ⟨j,y,d,r⟩ := t.cover _ (by omega) (a.bd x b)
      rw [← r] at eq
      by_cases h : i=j
      · subst j; exact ⟨y,fun _ => ⟨d,r⟩⟩
      rw [t.across _ _ _ _ hu d h] at eq; omega
    · exact ⟨0,fun h => False.elim (b h)⟩
  let g := fun x => choose (get x)
  have b : ∀ x, x ≤ X.n → g x ≤ (B i).n := fun x hx => (choose_spec (get x) hx).1
  have r : ∀ x, x ≤ X.n → q i (g x) = f x := fun x hx => (choose_spec (get x) hx).2
  refine ⟨g,b,fun x y hx hy eq => a.inj _ _ hx hy
    ((r x hx).symm.trans ((congrArg (q i) eq).trans (r y hy))),?_,?_⟩
  · intro x hx; rw [← t.col i _ (b x hx),r x hx,a.col x hx]
  · intro x y hx hy
    apply (t.sub i).inj _ _ ((B i).bound (b x hx) (b y hy)) (b _ (X.bound hx hy))
    rw [← t.inside i _ _ (b x hx) (b y hy),r x hx,r y hy,r _ (X.bound hx hy),a.meet _ _ hx hy]

theorem Split.casesEmb (s : Split X A p) (t : Split Y B q) (emb : X ≼ Y) :
    (∃ j, X ≼ B j) ∨ (X.col 0 = Y.col 0 ∧ Pairs Emb A B) := by
  obtain ⟨f,b,u,c,r⟩ := emb
  have a : Map X Y f := ⟨b,u,c,r⟩
  by_cases e : f 0 = 0
  · have pick : ∀ i, ∃ j y, y ≤ (B j).n ∧ q j y = f (p i 0) := by
      intro i
      have l := s.pos i 0 (Nat.zero_le _)
      have ne : f (p i 0) ≠ f 0 := fun v => Nat.ne_of_gt l
        (u _ _ (s.bd _ _ (Nat.zero_le _)) (Nat.zero_le _) v)
      exact t.cover _ (by omega) (b _ (s.bd i 0 (Nat.zero_le _)))
    have eq := c 0 (Nat.zero_le _)
    rw [e] at eq
    refine Or.inr ⟨eq.symm,fun i => choose (pick i),?_,?_⟩
    · intro i j g
      obtain ⟨x,hx,rx⟩ := choose_spec (pick i)
      obtain ⟨y,hy,ry⟩ := choose_spec (pick j)
      dsimp only at g
      rw [g] at rx hx
      apply byContradiction; intro ne
      have h := r _ _ (s.bd i 0 (Nat.zero_le _)) (s.bd j 0 (Nat.zero_le _))
      rw [s.across i j 0 0 (Nat.zero_le _) (Nat.zero_le _) ne,e,← ry,← rx,
        t.inside _ _ _ hx hy] at h
      exact Nat.ne_of_gt (t.pos _ _ ((B _).bound hx hy)) h
    · intro i
      obtain ⟨y,h,r'⟩ := choose_spec (pick i)
      exact t.route ((s.sub i).comp a) h r'
  obtain ⟨j,y,h,r'⟩ := t.cover _ (by omega) (b 0 (Nat.zero_le _))
  exact Or.inl ⟨j,t.route a h r'⟩

theorem Split.link (s : Split X A p) (t : Split Y B q)
    (col : X.col 0 = Y.col 0) (pairs : Pairs Emb A B) : X ≼ Y := by
  obtain ⟨f,inj,emb⟩ := pairs
  let g := fun i => choose (emb i)
  have a : ∀ i, Map (A i) (B (f i)) (g i) := by
    intro i
    obtain ⟨b,c,d,e⟩ := choose_spec (emb i); exact ⟨b,c,d,e⟩
  let r := fun i x => q (f i) (g i x)
  have h : ∀ i, Map (A i) Y (r i) := fun i => (a i).comp (t.sub _)
  have pick : ∀ x, ∃ y, (x=0 → y=0) ∧ ∀ i u, u ≤ (A i).n → p i u=x → y=r i u := by
    intro x
    by_cases b : 0<x ∧ x ≤ X.n
    · obtain ⟨i,u,e,rfl⟩ := s.cover x b.1 b.2
      refine ⟨r i u,fun v => False.elim (by omega),?_⟩
      intro j v d e'; obtain ⟨rfl,rfl⟩ := s.separate _ _ _ _ e d e'.symm; rfl
    exact ⟨0,fun _ => rfl,fun i u d e =>
      False.elim (b (e ▸ And.intro (s.pos i u d) (s.bd i u d)))⟩
  let w := fun x => choose (pick x)
  have z : w 0 = 0 := (choose_spec (pick 0)).1 rfl
  have eq : ∀ i u, u ≤ (A i).n → w (p i u) = r i u :=
    fun i u d => (choose_spec (pick _)).2 i u d rfl
  have bd : ∀ x, x ≤ X.n → w x ≤ Y.n := by
    intro x hx
    by_cases e : x=0
    · rw [e,z]; omega
    obtain ⟨i,u,d,rfl⟩ := s.cover x (by omega) hx
    rw [eq i u d]; exact (h i).bd u d
  have pos : ∀ x, x ≤ X.n → 0 < x → 0 < w x := by
    intro x b l; obtain ⟨i,u,d,rfl⟩ := s.cover x l b
    rw [eq i u d]; exact t.pos _ _ ((a i).bd u d)
  refine ⟨w,bd,?_,?_,?_⟩
  · intro x y b c e
    by_cases l : x=0
    · by_cases u : y=0
      · omega
      have := pos y c (by omega); rw [l,z] at e; omega
    have := pos x b (by omega)
    by_cases u : y=0
    · rw [u,z] at e; omega
    obtain ⟨i,v,d,rfl⟩ := s.cover x (by omega) b
    obtain ⟨j,k,m,rfl⟩ := s.cover y (by omega) c
    rw [eq _ _ d,eq _ _ m] at e
    have ij := inj i j (t.separate _ _ _ _ ((a i).bd v d) ((a j).bd k m) e).1
    subst j; exact congrArg (p i) ((h i).inj v k d m e)
  · intro x b
    by_cases l : x=0
    · rw [l,z,col]
    obtain ⟨i,v,d,rfl⟩ := s.cover x (by omega) b
    rw [eq _ _ d,(h i).col v d,s.col _ _ d]
  · intro x y b c
    by_cases l : x=0
    · rw [l,z,X.root _ c,Y.root _ (bd y c),z]
    by_cases u : y=0
    · rw [Y.comm _ _ (bd x b) (bd y c),X.comm _ _ b c,u,z,X.root _ b,Y.root _ (bd x b),z]
    obtain ⟨i,v,d,rfl⟩ := s.cover x (by omega) b
    obtain ⟨j,k,m,rfl⟩ := s.cover y (by omega) c
    rw [eq _ _ d,eq _ _ m]
    by_cases ij : i=j
    · subst j; rw [(h i).meet _ _ d m,s.inside _ _ _ d m,eq _ _ ((A i).bound d m)]
    rw [s.across _ _ _ _ d m ij,z]
    exact t.across _ _ _ _ ((a i).bd v d) ((a j).bd k m) (fun e => ij (inj i j e))

end Tree3.Rose

-- Tree3.Rose
namespace Tree3.Rose
open Classical
inductive T where
  | bud (c : Colour) {n : Nat} (a : Fin n → T) : T
open T

def mass : T → Nat
  | bud _ a => total (fun i => mass (a i)) + 1

def Real : T → Tree → Prop
  | bud c a, X => X.col 0 = c ∧ ∃ A p, Split X A p ∧ ∀ i, Real (a i) (A i)

variable {n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {X Y : Tree} {U V : T}
theorem positive (U : T) : 0 < mass U := by cases U; rw [mass]; omega

theorem smaller (c : Colour) (a : Fin n → T) (i) : mass (a i) < mass (bud c a) := by
  rw [mass]; exact Nat.lt_succ_of_le (total_at (fun j => mass (a j)) i)

theorem arity (c : Colour) (a : Fin n → T) : n < mass (bud c a) := by
  rw [mass]
  have h := total_le (u:=fun _ : Fin n => 1) (v:=fun i => mass (a i)) (fun i => positive _)
  rw [total_const,Nat.mul_one] at h; omega

theorem Real.size (h : Real U X) : X.total = mass U := by
  induction U generalizing X with
  | bud c a ih =>
    rw [Real] at h
    obtain ⟨_,A,p,s,r⟩ := h
    have eq : (fun i => (A i).total) = fun i => mass (a i) := funext (fun i => ih i (r i))
    have l := s.toSlots.size
    unfold span at l; rw [eq] at l
    rw [mass,← l]

theorem Real.into (h : Real U X) (g : Real U Y) : X ≼ Y := by
  induction U generalizing X Y with
  | bud c a ih =>
    rw [Real] at h g
    obtain ⟨e,A,p,s,r⟩ := h
    obtain ⟨f,B,q,t,v⟩ := g
    exact s.link t (e.trans f.symm) ⟨id,fun _ _ x => x,fun i => ih i (r i) (v i)⟩

theorem build (U) : ∃ X, Real U X := by
  induction U with
  | bud c a ih =>
    let A := fun i => choose (ih i)
    obtain ⟨X,e,p,s⟩ := assemble c A
    exact ⟨X,by rw [Real]; exact ⟨e,A,p,s,fun i => choose_spec (ih i)⟩⟩

theorem parse (X : Tree) : ∃ U, Real U X := by
  obtain ⟨n,A,p,s⟩ := decompose X
  have ih : ∀ i, ∃ U, Real U (A i) := by
    intro i
    have l := s.toSlots.size
    have t : (A i).total ≤ span A := total_at (fun j => (A j).total) i
    have : (A i).n < X.n := by unfold Tree.total at t; omega
    exact parse (A i)
  exact ⟨bud (X.col 0) (fun i => choose (ih i)),by rw [Real]; exact ⟨rfl,A,p,s,fun i => choose_spec (ih i)⟩⟩
termination_by X.n

noncomputable def tree (U : T) := choose (build U)
theorem realizes (U) : Real U (tree U) := choose_spec (build U)

def Sub (U V : T) : Prop := tree U ≼ tree V
infix:50 " ⊑ₜ " => Sub
theorem Sub.back (h : U ⊑ₜ V) (x : Real U X) (y : Real V Y) : X ≼ Y :=
  (x.into (realizes U)).trans (Emb.trans h ((realizes V).into y))
theorem Real.sub (x : Real U X) (y : Real V Y) (e : X ≼ Y) : U ⊑ₜ V :=
  ((realizes U).into x).trans (e.trans (y.into (realizes V)))
theorem Sub.refl (U : T) : U ⊑ₜ U := Emb.refl _
theorem Sub.trans {W} (p : U ⊑ₜ V) (q : V ⊑ₜ W) : U ⊑ₜ W := Emb.trans p q
theorem Sub.size (p : U ⊑ₜ V) : mass U ≤ mass V := by
  rw [← (realizes U).size,← (realizes V).size]
  exact Nat.succ_le_succ (Emb.size p)

theorem opened (c : Colour) (a : Fin n → T) :
    (tree (bud c a)).col 0 = c ∧ ∃ A p, Split (tree (bud c a)) A p ∧ ∀ i, Real (a i) (A i) := by
  have h := realizes (bud c a); rwa [Real] at h

theorem child (c : Colour) (a : Fin n → T) (i) : a i ⊑ₜ bud c a := by
  obtain ⟨_,A,p,s,h⟩ := opened c a
  exact (h i).sub (realizes _) (s.sub i).emb

theorem link (eq : c=d) (p : Pairs Sub a b) : bud c a ⊑ₜ bud d b := by
  obtain ⟨e,A,_,s,x⟩ := opened c a
  obtain ⟨f,B,_,t,y⟩ := opened d b
  obtain ⟨g,i,h⟩ := p
  exact s.link t (e.trans (eq.trans f.symm)) ⟨g,i,fun j => (h j).back (x j) (y _)⟩

theorem casesSub (h : bud c a ⊑ₜ bud d b) :
    (∃ j, bud c a ⊑ₜ b j) ∨ (c=d ∧ Pairs Sub a b) := by
  obtain ⟨e,A,_,s,x⟩ := opened c a
  obtain ⟨f,B,_,t,y⟩ := opened d b
  rcases s.casesEmb t h with ⟨j,hj⟩|⟨r,g,i,u⟩
  · exact Or.inl ⟨j,(realizes _).sub (y j) hj⟩
  exact Or.inr ⟨e.symm.trans (r.trans f),g,i,fun j => (x j).sub (y _) (u j)⟩

def Mono (z : Colour) (U : T) := Pure z (tree U)
theorem Mono.head (h : Mono z (bud c a)) : c = z :=
  (opened c a).1.symm.trans (h 0 (Nat.zero_le _))
theorem Mono.down (h : Mono z V) (e : U ⊑ₜ V) : Mono z U := Pure.pull h e
theorem mono (c : Colour) (a : Fin n → T) (h : ∀ i, Mono c (a i)) : Mono c (bud c a) := by
  obtain ⟨e,A,p,s,r⟩ := opened c a
  intro x hx
  by_cases b : x=0
  · rwa [b]
  obtain ⟨i,u,d,rfl⟩ := s.cover x (by omega) hx
  rw [s.col i u d]
  exact Pure.pull (h i) ((r i).into (realizes _)) u d
end Tree3.Rose

-- Tree3.Badges
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}

theorem fin_le (f : Fin n → Fin m) (u : ∀ i j, f i = f j → i=j) : n ≤ m := by
  let g := fun i => if h : i < n then (f ⟨i,h⟩).val else 0
  apply pigeon g
  · intro i hi; simpa only [g,dif_pos hi] using (f ⟨i,hi⟩).isLt
  · intro i j hi hj e
    simp only [g,dif_pos hi,dif_pos hj] at e
    exact congrArg Fin.val (u _ _ (Fin.ext e))

theorem Pairs.le (p : Pairs Sub a b) : n ≤ m := by
  obtain ⟨f,h,_⟩ := p; exact fin_le f h

def wash (z : Colour) : T → T
  | bud _ f => bud z (fun i => wash z (f i))

@[simp] theorem wash_mass (z U) : mass (wash z U) = mass U := by
  induction U with
  | bud c f ih =>
    rw [wash,mass,mass]
    exact congrArg (fun u => total u + 1) (funext ih)

theorem wash_mono (z U) : Mono z (wash z U) := by
  induction U with
  | bud c f ih => rw [wash]; exact mono _ _ ih

theorem wash_back (z) (x : Mono c U) (y : Mono c V) (e : wash z U ⊑ₜ wash z V) :
    U ⊑ₜ V := by
  induction V generalizing U with
  | bud d g ih =>
    cases U with
    | bud r f =>
      rw [wash,wash] at e
      rcases casesSub e with ⟨j,b⟩|⟨_,p,o,v⟩
      · rw [← wash] at b
        exact (ih j x (y.down (child _ _ j)) b).trans (child _ _ j)
      exact link (x.head.trans y.head.symm) ⟨p,o,fun i =>
        ih (p i) (x.down (child _ _ i)) (y.down (child _ _ _)) (v i)⟩

def single (z : Colour) := bud z (n:=0) Fin.elim0
def unary (z : Colour) (U : T) := bud z (fun _ : Fin 1 => U)
def fork (z : Colour) (U : T) := bud z (fun i : Fin 2 => if i.val=0 then U else single z)
noncomputable def badge (z : Colour) (W : T) (flag : Prop) :=
  if flag then unary z (unary z W) else fork z W

@[simp] theorem single_mass (z) : mass (single z) = 1 := by rw [single,mass,total]
@[simp] theorem unary_mass (z U) : mass (unary z U) = mass U + 1 := by
  rw [unary,mass,total_const,Nat.one_mul]
@[simp] theorem fork_mass (z U) : mass (fork z U) = mass U + 2 := by
  rw [fork,mass,total,total,total]
  change mass U + (mass (single z) + 0) + 1 = _
  rw [single_mass]
theorem badge_mass (z W r) : mass (badge z W r) = mass W + 2 := by
  unfold badge; split <;> simp

theorem badge_in (z W r) : W ⊑ₜ badge z W r := by
  have up : ∀ A, A ⊑ₜ unary z A := fun A => child z (fun _ : Fin 1 => A) 0
  unfold badge
  split
  · exact (up _).trans (up _)
  · exact child z (fun i : Fin 2 => if i.val=0 then W else single z) 0

theorem badge_pure (w : Mono z W) (r) : Mono z (badge z W r) := by
  have up : ∀ A, Mono z A → Mono z (unary z A) := fun _ h => mono _ _ (fun _ => h)
  unfold badge; split
  · exact up _ (up _ w)
  · unfold fork; apply mono; intro i; split
    · exact w
    · exact mono _ _ (fun j => Fin.elim0 j)

theorem link_only (e : bud c a ⊑ₜ bud d b) (s : mass (bud d b) ≤ mass (bud c a)) :
    c=d ∧ Pairs Sub a b := by
  rcases casesSub e with ⟨i,q⟩|r
  · have := q.size; have := smaller d b i; omega
  exact r

theorem badge_tag {r s : Prop} (e : badge z W r ⊑ₜ badge z W s) : r ↔ s := by
  have le : mass (badge z W s) ≤ mass (badge z W r) := by simp only [badge_mass, Nat.le_refl]
  unfold badge at e le
  split at e <;> split at e <;> simp_all only [↓reduceIte]
  · rename_i hr hs
    obtain ⟨f,_,v⟩ := (link_only e le).2
    have q := (v 0).size
    change mass (unary z W) ≤ mass (if (f 0).val=0 then W else single z) at q
    rw [unary_mass] at q
    have := positive W
    split at q <;> simp only [single_mass] at * <;> omega
  · have := (link_only e le).2.le; omega
end Tree3.Rose

-- Tree3.Pad
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}

def pad (t : Nat) (U : T) (a : Fin n → T) (i : Fin (t+n)) :=
  if h : i.val < n then a ⟨i.val,h⟩ else U

def front (t : Nat) (i : Fin n) : Fin (t+n) := ⟨i.val,by omega⟩
def rear (n : Nat) (i : Fin t) : Fin (t+n) := ⟨n+i.val,by omega⟩
@[simp] theorem front_pad (t U) (a : Fin n → T) (i) : pad t U a (front t i) = a i := by
  simp [pad,front]
@[simp] theorem rear_pad (U) (a : Fin n → T) (i : Fin t) : pad t U a (rear n i) = U := by
  unfold pad; rw [dif_neg (by unfold rear; dsimp; omega)]

theorem pad_size (t U) (a : Fin n → T) :
    total (fun i => mass (pad t U a i)) = total (fun i => mass (a i)) + t*mass U := by
  induction n with
  | zero =>
    simp only [pad,Nat.not_lt_zero,dif_neg,not_false_eq_true]
    rw [total_const,total,Nat.zero_add,Nat.add_zero]
  | succ n ih =>
    have e : (fun i : Fin (t+n) => mass (pad t U a i.succ)) =
        fun i => mass (pad t U (fun j : Fin n => a j.succ) i) := by
      funext i; simp only [pad,Fin.val_succ]; split <;> split
      · rfl
      · omega
      · omega
      · rfl
    rw [total,total.eq_2 _ (fun i => mass (a i))]; erw [e,ih]
    have head : pad t U a 0 = a 0 := by simp [pad]
    rw [head,Nat.add_assoc]

theorem peel_pad (p : Pairs Sub (pad t U a) (pad t V b)) (pos : 0 < t)
    (no : ∀ j, ¬ U ⊑ₜ b j) : U ⊑ₜ V ∧ Pairs Sub a b := by
  obtain ⟨f,inj,h⟩ := p
  have g : ∀ i : Fin t, m ≤ (f (rear n i)).val ∧ U ⊑ₜ V := by
    intro i
    have d := h (rear n i)
    rw [rear_pad,pad] at d
    split at d
    · exact False.elim (no _ d)
    · exact ⟨by omega,d⟩
  have l : ∀ i : Fin n, (f (front t i)).val < m := by
    intro i
    apply Nat.lt_of_not_ge
    intro s
    let j : Fin (t+1) → Fin (t+n) := Fin.cases (front t i) (rear n)
    have low : ∀ k, m ≤ (f (j k)).val := by
      intro k; cases k using Fin.cases with
      | zero => exact s
      | succ k => exact (g k).1
    have u : ∀ x y, j x = j y → x = y := by
      intro x y e
      cases x using Fin.cases <;> cases y using Fin.cases
      · rfl
      · rename_i k
        have v : i.val = n+k.val := congrArg Fin.val e; omega
      · rename_i k
        have v : n+k.val = i.val := congrArg Fin.val e; omega
      · rename_i k w
        have v : n+k.val = n+w.val := congrArg Fin.val e
        exact congrArg Fin.succ (Fin.ext (Nat.add_left_cancel v))
    let F := fun k => (⟨(f (j k)).val-m,by have := low k; omega⟩ : Fin t)
    have q := fin_le F (by
      intro x y e; apply u; apply inj; apply Fin.ext
      have a := low x; have b := low y
      have r := congrArg Fin.val e
      unfold F at r; dsimp only at r; omega)
    omega
  refine ⟨(g ⟨0,pos⟩).2,fun i => ⟨(f (front t i)).val,l i⟩,?_,?_⟩
  · intro i j e
    have d := congrArg Fin.val e
    have v := inj (front t i) (front t j) (Fin.ext d)
    have q := congrArg Fin.val v
    exact Fin.ext q
  · intro i; have q := h (front t i); rwa [front_pad,pad,dif_pos (l i)] at q
end Tree3.Rose

-- Tree3.Mark
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
noncomputable section

structure Scheme (t : Nat) where
  z : Colour
  out : Colour
  stop : Colour
  data : Colour
  P : T
  Q : T
  p : Mono out P
  q : Mono data Q
  ht : 3 ≤ t
  bp : mass P ≤ t
  bq : mass Q ≤ t

namespace Scheme
variable (s : Scheme t)
def EndAt (U : T) := match U with
  | bud c a => (c = s.out ∨ c = s.stop) ∧ ∀ i, Mono s.data (a i) ∧ ¬ s.Q ⊑ₜ a i

def sign (c : Colour) := badge s.z (wash s.z s.Q) (c=s.out)
def group (c : Colour) (a : Fin n → T) :=
  pad t (s.sign c) (fun i => wash s.z (a i))
def mark : T → T
  | bud c a => bud s.z (s.group c a)

theorem sign_size (c) : mass (s.sign c) = mass s.Q+2 := by rw [sign,badge_mass,wash_mass]
theorem mark_size (U) : mass (s.mark U) = mass U + t*(mass s.Q+2) := by
  cases U with
  | bud c a =>
    rw [mark,group,mass,pad_size,s.sign_size,mass]
    simp only [wash_mass]; omega

theorem mark_mono (U) : Mono s.z (s.mark U) := by
  cases U with
  | bud c a =>
    rw [mark]; apply mono; intro i; unfold group pad; split
    · exact wash_mono _ _
    · exact badge_pure (wash_mono _ _) _

theorem inside_mark (U) : wash s.z s.Q ⊑ₜ s.mark U := by
  cases U with
  | @bud c n a =>
    have q := child s.z (s.group c a) (rear n (⟨0,by have := s.ht; omega⟩ : Fin t))
    unfold group at q; rw [rear_pad] at q
    exact (badge_in _ _ _).trans q

theorem no_entry (v : s.EndAt (bud d b)) (j : Fin (t+m)) (U) :
    ¬ s.mark U ⊑ₜ s.group d b j := by
  unfold group pad; split
  · rename_i hj
    intro e
    exact (v.2 ⟨_,hj⟩).2 (wash_back _ s.q (v.2 ⟨_,hj⟩).1 ((s.inside_mark _).trans e))
  · intro e
    have a := e.size
    rw [mark_size,sign_size] at a
    have := positive U
    have := Nat.mul_le_mul_right (mass s.Q+2) (show 1 ≤ t by have := s.ht; omega)
    rw [Nat.one_mul] at this
    omega

theorem unmark (u : s.EndAt U) (v : s.EndAt V) (e : s.mark U ⊑ₜ s.mark V) :
    U ⊑ₜ V := by
  cases U with
  | bud x f =>
    cases V with
    | bud y g =>
      rw [mark,mark] at e
      rcases casesSub e with ⟨j,q⟩|⟨_,h⟩
      · exact False.elim (s.no_entry v j (bud x f) q)
      unfold group at h
      have no : ∀ j, ¬ s.sign x ⊑ₜ wash s.z (g j) := fun j q =>
        (v.2 j).2 (wash_back _ s.q (v.2 j).1 ((badge_in _ _ _).trans q))
      obtain ⟨sg,i,inj,r⟩ := peel_pad h (by have := s.ht; omega) no
      have l : x=s.out ↔ y=s.out := badge_tag sg
      have eq : x=y := by
        rcases u.1 with a|a
        · exact a.trans (l.mp a).symm
        rcases v.1 with b|b
        · exact (l.mpr b).trans b.symm
        exact a.trans b.symm
      exact link eq ⟨i,inj,fun j => wash_back _ (u.2 j).1 (v.2 _).1 (r j)⟩
end Scheme
end
end Tree3.Rose

-- Tree3.Stamp
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
noncomputable section
namespace Scheme
variable (s : Scheme t) {P Q : T}

def stamp (U : T) : T → T
  | @bud _ n f => if n=0 then s.mark U else bud s.z (fun i => stamp U (f i))

theorem stamp_mono (U P) : Mono s.z (s.stamp U P) := by
  induction P with
  | bud c f ih =>
    rw [stamp]; split
    · exact s.mark_mono _
    · exact mono _ _ ih

theorem stamp_bound (U P) : mass (s.stamp U P) ≤ mass (s.mark U) * mass P := by
  induction P with
  | @bud c n f ih =>
    rw [stamp]; split
    · rename_i e; subst n; rw [mass,total,Nat.mul_one]; exact Nat.le_refl _
    · rw [mass,mass,Nat.mul_succ,← total_mul]
      exact Nat.add_le_add (total_le ih) (positive _)

theorem contains (U P) : s.mark U ⊑ₜ s.stamp U P := by
  induction P with
  | @bud c n f ih =>
    rw [stamp]; split
    · exact Sub.refl _
    · rename_i e
      let i : Fin n := ⟨0,by omega⟩
      exact (ih i).trans (child s.z (fun k => s.stamp U (f k)) i)

theorem mark_below (v : s.EndAt V) (e : s.stamp U P ⊑ₜ s.mark V)
    (j : Fin n) (eq : P = bud c a) : False := by
  subst P
  have nz : n ≠ 0 := by have := j.isLt; omega
  rw [stamp,if_neg nz] at e
  cases V with
  | bud y g =>
    rw [mark] at e
    rcases casesSub e with ⟨i,h⟩|⟨_,p,_,q⟩
    · apply s.no_entry v i U; apply (s.contains U (bud c a)).trans; rw [stamp,if_neg nz]; exact h
    · exact s.no_entry v (p j) U ((s.contains _ _).trans (q j))

theorem leaf_in (x : Mono c P) (y : Mono c Q) (eq : P = bud d a) (e : n=0) : P ⊑ₜ Q := by
  subst P; subst n
  cases Q with
  | bud k b =>
    exact link (x.head.trans y.head.symm)
      ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem stamp_match (v : s.EndAt V) (x : Mono c P) (y : Mono c Q)
    (small : mass Q ≤ t) (e : s.stamp U P ⊑ₜ s.stamp V Q) :
    P ⊑ₜ Q ∧ s.mark U ⊑ₜ s.mark V := by
  induction Q generalizing P with
  | @bud d m b ih =>
    rw [stamp] at e
    split at e
    · cases P with
      | @bud f n a =>
        have nz : n=0 := by
          apply byContradiction; intro ne
          exact s.mark_below v e (⟨0,by omega⟩ : Fin n) rfl
        exact ⟨leaf_in x y rfl nz,(s.contains _ _).trans e⟩
    · rename_i pos
      have recu : ∀ i, ∀ {R}, Mono c R → s.stamp U R ⊑ₜ s.stamp V (b i) →
          R ⊑ₜ b i ∧ s.mark U ⊑ₜ s.mark V :=
        fun i _ z w => ih i z (y.down (child _ _ i))
          (Nat.le_trans (Nat.le_of_lt (smaller d b i)) small) w
      have go : ∀ j, s.stamp U P ⊑ₜ s.stamp V (b j) →
          P ⊑ₜ bud d b ∧ s.mark U ⊑ₜ s.mark V := by
        intro j h; have r := recu j x h
        exact ⟨r.1.trans (child _ _ j),r.2⟩
      cases P with
      | @bud f n a =>
        rw [stamp] at e
        split at e
        · cases U with
          | bud w g =>
            rw [mark] at e
            rcases casesSub e with ⟨j,h⟩|⟨_,r⟩
            · apply go j; rw [stamp,if_pos (by assumption),mark]; exact h
            · have l := r.le; have u := arity d b; omega
        · rename_i nz
          rcases casesSub e with ⟨j,h⟩|⟨_,q,inj,r⟩
          · apply go j; rw [stamp,if_neg nz]; exact h
          have all := fun i => recu (q i) (x.down (child _ _ i)) (r i)
          exact ⟨link (x.head.trans y.head.symm) ⟨q,inj,fun i => (all i).1⟩,
            (all ⟨0,by omega⟩).2⟩

theorem no_strict (v : s.EndAt V) (i : Fin n) (e : s.P = bud c a)
    (h : s.stamp U s.P ⊑ₜ s.stamp V (a i)) : False := by
  have b := smaller c a i
  rw [← e] at b
  have y := s.p; rw [e] at y
  have r := s.stamp_match v s.p (y.down (child _ _ i))
    (Nat.le_trans (Nat.le_of_lt b) s.bp) h
  exact Nat.not_le_of_gt b r.1.size

end Scheme
end
end Tree3.Rose

-- Tree3.Encode
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
noncomputable section
namespace Scheme
variable (s : Scheme t) {P Q : T}

def Final (c : Colour) (n : Nat) := c ≠ s.out ∨ n=0
def Ok : T → Prop
  | @bud c n f =>
    if s.Final c n then s.EndAt (bud c f)
    else (¬ s.P ⊑ₜ bud c f) ∧ ∀ i, Ok (f i)
def encode : T → T
  | @bud c n f =>
    if s.Final c n then s.stamp (bud c f) s.P
    else bud s.z (fun i => encode (f i))

theorem pure_encode (U) : Mono s.z (s.encode U) := by
  induction U with
  | bud c a ih =>
    rw [encode]; split
    · exact s.stamp_mono _ _
    · exact mono _ _ ih

theorem cost_encode (U) : mass (s.encode U) ≤ 4*t^3*mass U := by
  have ht := s.ht
  have pos := positive U
  induction U with
  | @bud c n a ih =>
    rw [encode]; split
    · apply Nat.le_trans (s.stamp_bound _ _)
      have q := s.bq
      have x := Nat.mul_le_mul_left t (show mass s.Q + 2 ≤ 2*t by omega)
      have u := Nat.mul_le_mul (show 1 ≤ t from by omega) (show 1 ≤ t from by omega)
      have l : t*(2*t) = 2*(t*t) := by rw [← Nat.mul_assoc,Nat.mul_comm t 2,Nat.mul_assoc]
      have y := Nat.mul_le_mul_left (t*(mass s.Q+2)) pos
      have r := Nat.mul_le_mul_right (mass (bud c a)) (show 1+t*(mass s.Q+2) ≤ 4*(t*t) by omega)
      rw [Nat.add_mul,Nat.one_mul] at r
      have b : mass (s.mark (bud c a)) ≤ 4*(t*t)*mass (bud c a) := by
        rw [s.mark_size]; omega
      apply Nat.le_trans (Nat.mul_le_mul b s.bp)
      rw [Nat.mul_right_comm _ (mass (bud c a)),Nat.mul_assoc 4,← Nat.pow_two,Nat.pow_succ t 2]
      exact Nat.le_refl _
    · rw [mass,mass,Nat.mul_succ,← total_mul]
      apply Nat.add_le_add
      · exact total_le (fun i => ih i (positive _))
      · exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))

theorem carries (u : s.Ok U) : ∃ A, s.EndAt A ∧ s.stamp A s.P ⊑ₜ s.encode U := by
  induction U with
  | @bud c n a ih =>
    rw [encode]; rw [Ok] at u
    split
    · rename_i e; rw [if_pos e] at u; exact ⟨_,u,Sub.refl _⟩
    · rename_i e; rw [if_neg e] at u
      have hn : n ≠ 0 := fun h => e (Or.inr h)
      let i : Fin n := ⟨0,by omega⟩
      obtain ⟨A,h,b⟩ := ih i (u.2 i)
      exact ⟨A,h,b.trans (child s.z (fun j => s.encode (a j)) i)⟩

theorem hit (u : s.EndAt U) (v : s.Ok V) (x : Mono s.out P)
    (e : s.stamp U P ⊑ₜ s.encode V) (no : ¬ U ⊑ₜ V) : P ⊑ₜ V := by
  induction V generalizing P with
  | @bud d m b ih =>
    rw [Ok] at v; rw [encode] at e
    split at e
    · rename_i f; rw [if_pos f] at v
      exact False.elim (no (s.unmark u v (s.stamp_match v x s.p s.bp e).2))
    · rename_i f; rw [if_neg f] at v
      have y : d = s.out := by apply byContradiction; exact fun h => f (Or.inl h)
      have go : ∀ i, ∀ {R}, Mono s.out R → s.stamp U R ⊑ₜ s.encode (b i) → R ⊑ₜ b i :=
        fun i _ r t => ih i (v.2 i) r t (fun h => no (h.trans (child _ _ i)))
      cases P with
      | @bud w n a =>
        rw [stamp] at e
        split at e
        · rename_i l; subst n
          exact link (x.head.trans y.symm) ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
        · rename_i l
          rcases casesSub e with ⟨j,h⟩|⟨_,g,inj,q⟩
          · apply Sub.trans _ (child _ _ j); apply go j x; rw [stamp,if_neg l]; exact h
          · exact link (x.head.trans y.symm)
              ⟨g,inj,fun i => go (g i) (x.down (child _ _ i)) (q i)⟩

theorem terminal (u : s.EndAt U) (v : s.Ok V)
    (e : s.stamp U s.P ⊑ₜ s.encode V) : U ⊑ₜ V := by
  apply byContradiction; intro no
  have h := s.hit u v s.p e no
  cases V with
  | @bud d m b =>
    rw [Ok] at v; rw [encode] at e
    by_cases f : s.Final d m
    · rw [if_pos f] at v e
      exact no (s.unmark u v (s.stamp_match v s.p s.p s.bp e).2)
    · rw [if_neg f] at v; exact v.1 h

theorem rigid (v : s.EndAt V) (i : Fin n) (eq : s.stamp V s.P = bud c a)
    (e : s.stamp U s.P ⊑ₜ a i) : False := by
  generalize k : s.P = R at eq
  cases R with
  | @bud r l g =>
    rw [stamp] at eq
    split at eq
    · cases V with
      | bud w b =>
        rw [mark] at eq
        cases eq
        exact s.no_entry v i U ((s.contains _ _).trans e)
    · cases eq; exact s.no_strict v i k e

theorem reflect (u : s.Ok U) (v : s.Ok V) (e : s.encode U ⊑ₜ s.encode V) : U ⊑ₜ V := by
  induction V generalizing U with
  | @bud d m b ih =>
    cases U with
    | @bud c n a =>
      rw [Ok] at u
      by_cases x : s.Final c n
      · rw [if_pos x] at u
        rw [encode,if_pos x] at e
        exact s.terminal u v e
      rw [if_neg x] at u
      rw [encode,if_neg x] at e
      rw [Ok] at v
      rw [encode] at e
      by_cases y : s.Final d m
      · rw [if_pos y] at v e
        have hn : n ≠ 0 := fun h => x (Or.inr h)
        let i : Fin n := ⟨0,by omega⟩
        obtain ⟨A,_,r⟩ := s.carries (u.2 i)
        generalize k : s.stamp (bud d b) s.P = R at e
        cases R with
        | bud z g =>
          rcases casesSub e with ⟨j,h⟩|⟨_,f,_,q⟩
          · exact False.elim (s.rigid v j k (r.trans
              ((child s.z (fun l => s.encode (a l)) i).trans h)))
          · exact False.elim (s.rigid v (f i) k (r.trans (q i)))
      · rw [if_neg y] at v e
        rcases casesSub e with ⟨j,h⟩|⟨_,f,inj,q⟩
        · apply Sub.trans _ (child _ _ j); apply ih j _ (v.2 j)
          · rw [encode,if_neg x]; exact h
          · rw [Ok,if_neg x]; exact u
        · have p : c = s.out := by apply byContradiction; exact fun h => x (Or.inl h)
          have r : d = s.out := by apply byContradiction; exact fun h => y (Or.inl h)
          exact link (p.trans r.symm) ⟨f,inj,fun i => ih _ (u.2 i) (v.2 _) (q i)⟩

end Scheme
end
end Tree3.Rose

-- Tree3.Marker
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
noncomputable section

variable {X Y : Tree}
theorem allow_down {R : Restrictions t} (h : R.allowed Y) (e : X ≼ Y) : R.allowed X := by
  refine ⟨?_,fun b => h.2.1 (b.trans e),fun b => h.2.2.1 (b.trans e),
    fun b => h.2.2.2 (b.trans e)⟩
  obtain ⟨f,b,_,c,_⟩ := e
  intro i a; rw [← c i a]; exact h.1 _ (b _ a)

theorem pair_into {P : Tree} (size : P.n=1) (root : X.col 0 = P.col 0)
    {i} (a : 0<i) (b : i ≤ X.n) (h : X.col i = P.col 1) : P ≼ X := by
  let f := fun j : Nat => if j=0 then 0 else i
  have uu : ∀ j, j ≤ P.n → j=0 ∨ j=1 := by omega
  refine ⟨f,?_,?_,?_,?_⟩
  · intro j _; unfold f; split <;> omega
  · intro j k u v e; unfold f at e; split at e <;> split at e <;> omega
  · intro j u; rcases uu j u with rfl|rfl
    · exact root
    · exact h
  · intro j k u v
    rcases uu j u with rfl|rfl <;> rcases uu k v with rfl|rfl
    · rw [P.idem _ u,X.idem _ (show f 0 ≤ X.n from Nat.zero_le _)]
    · rw [P.root _ v]; exact X.root i b
    · rw [P.comm _ _ u v,P.root _ u]
      exact (X.comm i 0 b (Nat.zero_le _)).trans (X.root i b)
    · rw [P.idem _ u]; exact X.idem _ b

def other (R : Restrictions t) (c : Colour) := if c=R.b then R.c else R.b
theorem other_mem (R : Restrictions t) (c) : other R c = R.b ∨ other R c = R.c := by
  unfold other; split <;> simp
theorem both (R : Restrictions t) (c) (h : c=R.b ∨ c=R.c) (x) (k : x=R.b ∨ x=R.c) :
    x=other R c ∨ x=c := by
  unfold other; have := R.diff
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> simp [Ne.symm this]

theorem missing (R : Restrictions t) (c) (h : c=R.b ∨ c=R.c) :
    ∃ P, Mono c P ∧ mass P ≤ t ∧ ∀ Y, R.allowed Y → ¬ tree P ≼ Y := by
  have get : ∃ X, Pure c X ∧ X.n < t ∧ ∀ Y, R.allowed Y → ¬ X ≼ Y := by
    rcases h with rfl|rfl
    · exact ⟨R.B,R.colB,R.sizeB.2,fun _ a => a.2.2.1⟩
    · exact ⟨R.C,R.colC,R.sizeC.2,fun _ a => a.2.2.2⟩
  obtain ⟨X,q,b,no⟩ := get
  obtain ⟨P,p⟩ := parse X
  exact ⟨P,q.pull ((realizes _).into p),by rw [← p.size]; exact b,
    fun Y a e => no Y a ((p.into (realizes P)).trans e)⟩

theorem choose_scheme (R : Restrictions t) (z) (h : 3 ≤ t) :
    ∃ s : Scheme t, s.z=z ∧ ∀ U, R.allowed (tree U) → s.Ok U := by
  let w := R.pair.col 0
  let y := R.pair.col 1
  obtain ⟨P,p,l,no⟩ := missing R _ (other_mem R w)
  obtain ⟨Q,q,b,nq⟩ := missing R _ (other_mem R y)
  let s : Scheme t := ⟨z,other R w,w,other R y,P,Q,p,q,h,l,b⟩
  refine ⟨s,rfl,?_⟩
  intro U
  induction U with
  | @bud c n a ih =>
    intro v
    have all : ∀ i, R.allowed (tree (a i)) :=
      fun i => allow_down v (child c a i)
    rw [Scheme.Ok]; split
    · rename_i f
      obtain ⟨e,A,u,k,r⟩ := opened c a
      have mem := both R w (R.palette 0 (Nat.zero_le _)) _ (v.1 0 (Nat.zero_le _))
      rw [e] at mem
      refine ⟨mem,?_⟩
      intro i
      have ne : n ≠ 0 := fun u => by have := i.isLt; omega
      have cw : c = w := mem.resolve_left (f.resolve_right ne)
      refine ⟨?_,nq _ (all i)⟩
      have g : Pure (other R y) (A i) := by
        intro j hj
        have t := both R y (R.palette 1 (by have := R.pair_size; omega)) _
          (v.1 _ (k.bd i j hj))
        rw [← k.col _ _ hj]
        exact t.resolve_right (fun eq => v.2.1
          (pair_into R.pair_size (e.trans cw) (k.pos i j hj) (k.bd _ _ hj) eq))
      exact g.pull ((realizes _).into (r i))
    · exact ⟨no _ v,fun i => ih i (all i)⟩

theorem markers : MarkerLemma := by
  intro t h R z
  obtain ⟨s,rfl,ok⟩ := choose_scheme R z h
  let f := fun X => choose (parse X)
  have rep : ∀ X, Real (f X) X := fun X => choose_spec (parse X)
  have good : ∀ X, R.allowed X → s.Ok (f X) := fun X a =>
    ok _ (allow_down a ((realizes _).into (rep X)))
  refine ⟨fun X => tree (s.encode (f X)),?_,?_⟩
  · intro X _
    refine ⟨s.pure_encode _,?_⟩
    change (tree (s.encode (f X))).total ≤ 4*t^3*X.total
    rw [(realizes _).size,(rep X).size]
    exact s.cost_encode _
  · intro X Y a b e
    exact (s.reflect (good X a) (good Y b) e).back (rep X) (rep Y)

end
end Tree3.Rose

-- Tree3.Catch
namespace Tree3
open Classical Rose
variable {X Y Z : Tree} {z : Colour} {t : Nat}

def Short (z : Colour) (t : Nat) (X Y : Tree) : Prop :=
  Y.n < t ∧ ¬Pure z Y ∧ Y ≼ X

def Separated (s : Seq) (n : Nat) : Prop :=
  ∀ i j, i < j → j < n → ¬ s i ≼ s j

theorem Rare.cover (h : Rare z t X) :
    ∃ (s : Seq) (n : Nat), n < t^7 ∧ (∀ i, i < n → (s i).n < t) ∧
      ∀ Y, Short z t X Y → ∃ j, j < n ∧ Same Y (s j) := by
  let P := fun n => ∃ s : Seq, (∀ j, j < n → Short z t X (s j)) ∧ Separated s n
  obtain ⟨n,_,⟨s,a,b⟩,mx⟩ := largest (P:=P) (n:=t^7)
    ⟨0,Nat.zero_le _,fun _ => X,fun _ q => False.elim (by omega),fun _ _ _ q => False.elim (by omega)⟩
  have lt := h s n a b
  refine ⟨s,n,lt,fun i hi => (a i hi).1,?_⟩
  intro Y ok
  have blk : ∀ i, i ≤ n → Free s i Y → ∃ j, i ≤ j ∧ j < n ∧ Y ≼ s j := by
    intro i u fr
    apply byContradiction; intro no
    have late := fun j p q e => no ⟨j,p,q,e⟩
    apply Nat.not_succ_le_self n
    apply mx (n+1) lt
    refine ⟨insertAt s i Y,?_,?_⟩
    · intro j hj; unfold insertAt; split
      · exact a _ (by omega)
      split
      · exact ok
      · exact a _ (by omega)
    · intro j k jk hk
      unfold insertAt
      split <;> split
      · exact b _ _ jk (by omega)
      · split
        · exact fr _ (by omega)
        · exact b _ _ (by omega) (by omega)
      · split
        · omega
        · split
          · omega
          · exact late _ (by omega) (by omega)
      · split
        · omega
        · split
          · omega
          · exact b _ _ (by omega) (by omega)
  obtain ⟨i,hi,d,f⟩ := first_witness (P:=fun i => i=n ∨ s i ≼ Y) (n:=n)
    ⟨n,Nat.le_refl _,Or.inl rfl⟩
  obtain ⟨j,u,v,w⟩ := blk i hi (fun j b e => f j b (Or.inr e))
  have e := d.resolve_left (by omega)
  have ij : i=j := by
    by_cases r : i<j
    · exact False.elim (b _ _ r v (e.trans w))
    omega
  subst j; exact ⟨i,v,w,e⟩

def Hit (X : Tree) (f : Nat → Nat) (x : Nat) : Prop := ∃ i, i ≤ X.n ∧ f i=x

theorem Rose.Map.range_count {f} (h : Map X Y f) : card Y (Hit X f) = X.total := by
  apply Nat.le_antisymm
  · have get : ∀ j, ∃ i, Hit X f j → i ≤ X.n ∧ f i=j := by
      intro j; by_cases e : Hit X f j
      · obtain ⟨i,a,b⟩ := e; exact ⟨i,fun _ => ⟨a,b⟩⟩
      exact ⟨0,fun p => False.elim (e p)⟩
    apply count_out _ (fun j => choose (get j))
    · exact fun j _ a => Nat.lt_succ_of_le (choose_spec (get j) a).1
    · intro i j _ _ a b e
      exact (choose_spec (get i) a).2.symm.trans ((congrArg f e).trans (choose_spec (get j) b).2)
  · apply count_in f
    · exact fun i hi => ⟨Nat.lt_succ_of_le (h.bd i (Nat.le_of_lt_succ hi)),i,Nat.le_of_lt_succ hi,rfl⟩
    · exact fun i j a b => h.inj i j (Nat.le_of_lt_succ a) (Nat.le_of_lt_succ b)

theorem Rose.Map.factor {f g} (a : Map X Z f) (b : Map Y Z g)
    (inc : ∀ i, i ≤ Z.n → Hit X f i → Hit Y g i) : X ≼ Y := by
  have pick : ∀ i, ∃ j, i ≤ X.n → j ≤ Y.n ∧ g j = f i := by
    intro i; by_cases e : i ≤ X.n
    · obtain ⟨j,u,r⟩ := inc _ (a.bd _ e) ⟨i,e,rfl⟩
      exact ⟨j,fun _ => ⟨u,r⟩⟩
    exact ⟨0,fun h => False.elim (e h)⟩
  let p := fun i => choose (pick i)
  have bd : ∀ i, i ≤ X.n → p i ≤ Y.n := fun i h => (choose_spec (pick i) h).1
  have eq : ∀ i, i ≤ X.n → g (p i) = f i := fun i h => (choose_spec (pick i) h).2
  refine ⟨p,bd,fun i j x y e => a.inj _ _ x y
    ((eq _ x).symm.trans ((congrArg g e).trans (eq _ y))),?_,?_⟩
  · intro i x; rw [← b.col _ (bd _ x),eq _ x,a.col _ x]
  · intro i j x y
    apply b.inj _ _ (Y.bound (bd _ x) (bd _ y)) (bd _ (X.bound x y))
    rw [← b.meet _ _ (bd _ x) (bd _ y),eq _ x,eq _ y,eq _ (X.bound x y),a.meet _ _ x y]
end Tree3

-- Tree3.Enlarge
namespace Tree3
open Classical Rose
variable {X Y : Tree} {z : Colour} {t : Nat}

theorem add_tight {P} (c : Closed X P) {x} (hx : x ≤ X.n) :
    ∃ Q, Closed X Q ∧ Q x ∧ (∀ i, P i → Q i) ∧ card X Q ≤ card X P + 2 := by
  let R := fun d => ∃ i, P i ∧ X.meet x i = d
  obtain ⟨d,hd,⟨i,u,e⟩,top⟩ := largest (n:=X.n) (P:=R)
    ⟨X.meet x 0,X.bound hx (Nat.zero_le _),0,c.zero,rfl⟩
  have hi := c.inside _ u
  have dx := meet_left (X:=X) hx hi
  rw [e] at dx
  have narrow : ∀ j, P j → P (X.meet x j) ∨ X.meet x j = d := by
    intro j v
    have hj := c.inside _ v
    have sj := meet_left (X:=X) hx hj
    have le := top _ sj.1 ⟨j,v,rfl⟩
    by_cases eq : X.meet x j = d
    · exact Or.inr eq
    have cj : X.meet d j = X.meet x j := by
      rw [← dx.2.2,X.assoc _ _ _ hd hx hj]
      rcases X.chain _ _ _ hd sj.1 hx dx.2.2 sj.2.2 with a|a
      · have := X.below _ _ sj.1 hd
        rw [X.comm _ _ sj.1 hd,a] at this; omega
      · exact a
    have dj : X.meet d (X.meet i j) = X.meet x j := by
      rw [← X.assoc _ _ _ hd hi hj]
      have di := meet_left (X:=X) hi hx
      rw [X.comm _ _ hi hx,e] at di
      rw [di.2.2,cj]
    have r := X.chain d (X.meet i j) i hd (X.bound hi hj) hi
      (by rw [← e,X.comm _ _ hx hi]; exact (meet_left hi hx).2.2) (meet_left hi hj).2.2
    rw [dj] at r
    exact Or.inl ((r.resolve_left eq).symm ▸ c.meet _ _ u v)
  let A := fun i => P i ∨ i=d
  let Q := fun i => A i ∨ i=x
  have inside : ∀ j, Q j → j ≤ X.n := by
    rintro j ((v|rfl)|rfl)
    · exact c.inside _ v
    · exact hd
    · exact hx
  have ad : ∀ j, P j → Q (X.meet x j) := fun j v => Or.inl (narrow j v)
  have old : ∀ j k, P j → Q k → Q (X.meet j k) := by
    rintro j k v ((w|rfl)|rfl)
    · exact Or.inl (Or.inl (c.meet _ _ v w))
    · rw [← e,← X.assoc _ _ _ (c.inside _ v) hx hi,X.comm _ _ (c.inside _ v) hx,
        X.assoc _ _ _ hx (c.inside _ v) hi]
      exact ad _ (c.meet _ _ v u)
    · rw [X.comm _ _ (c.inside _ v) hx]; exact ad _ v
  have newx : ∀ j, Q j → Q (X.meet x j) := by
    rintro j ((v|rfl)|rfl)
    · exact ad _ v
    · rw [X.comm _ _ hx hd,dx.2.2]; exact Or.inl (Or.inr rfl)
    · rw [X.idem _ hx]; exact Or.inr rfl
  refine ⟨Q,⟨Or.inl (Or.inl c.zero),inside,?_⟩,Or.inr rfl,
    fun _ p => Or.inl (Or.inl p),?_⟩
  · rintro j k ((v|rfl)|rfl) w
    · exact old _ _ v w
    · rw [← e,X.assoc _ _ _ hx hi (inside _ w)]; exact newx _ (old _ _ u w)
    · exact newx _ w
  · have a : card X A ≤ card X P + count X.total (fun i => i=d) := count_union (fun _ _ h => h)
    have b : card X Q ≤ card X A + count X.total (fun i => i=x) := count_union (fun _ _ h => h)
    have := count_one (n:=X.total) (x:=d)
    have := count_one (n:=X.total) (x:=x)
    omega

theorem enlarge (nz : ¬Pure z X) (emb : Y ≼ X) (size : Y.total + 3 ≤ t) :
    ∃ Z, Short z t X Z ∧ Y ≼ Z ∧ Z.total ≤ Y.total + 3 := by
  obtain ⟨f,b,j,g,l⟩ := emb
  have m : Map Y X f := ⟨b,j,g,l⟩
  let P := fun x => Hit Y f x ∨ x=0
  have bd : ∀ i, P i → i ≤ X.n := by
    rintro i (⟨u,h,rfl⟩|rfl)
    · exact b _ h
    · omega
  have c : Closed X P := by
    refine ⟨Or.inr rfl,bd,?_⟩
    intro i k a q
    have ai := bd i a; have ak := bd k q
    rcases a with ⟨u,h,rfl⟩|rfl
    · rcases q with ⟨v,d,rfl⟩|rfl
      · rw [l _ _ h d]; exact Or.inl ⟨_,Y.bound h d,rfl⟩
      rw [X.comm _ _ ai ak,X.root _ ai]; exact Or.inr rfl
    · rw [X.root _ ak]; exact Or.inr rfl
  have le : card X P ≤ card X (Hit Y f) + count X.total (fun i => i=0) :=
    count_union (fun _ _ u => u)
  rw [m.range_count] at le
  have ex : ∃ x, x ≤ X.n ∧ X.col x ≠ z := by
    apply byContradiction; intro no
    exact nz (fun i h => byContradiction (fun e => no ⟨i,h,e⟩))
  obtain ⟨x,hx,ne⟩ := ex
  obtain ⟨Q,d,qx,inc,ct⟩ := add_tight c hx
  have := count_one (n:=X.total) (x:=0)
  have pos : 0 < card X Q := count_pos (Nat.lt_succ_of_le hx) qx
  obtain ⟨Z,v,r,p,_,pb,pi,pc,pm⟩ := induce d (l:=card X Q-1) (by omega)
  have a : ∀ i, i ≤ Y.n → Q (f i) := fun i h => inc _ (Or.inl ⟨i,h,rfl⟩)
  refine ⟨Z,⟨by omega,fun h => ne ((pc _ qx).symm.trans (h _ (by rw [v]; exact pb _ qx))),r⟩,
    ⟨fun i => p (f i),fun i u => by rw [v]; exact pb _ (a i u),
    fun i k u w e => j i k u w (pi _ _ (a i u) (a k w) e),?_,?_⟩,
    by unfold Tree.total at *; omega⟩
  · intro i u; rw [pc _ (a i u),g _ u]
  · intro i k u w; rw [pm _ _ (a i u) (a k w),l _ _ u w]
end Tree3

-- Tree3.Diversity
namespace Tree3
open Classical Rose Coding
variable {X Y Z : Tree} {z : Colour} {t : Nat}

noncomputable def omitted (Z X : Tree) (f : Nat → Nat) (i : Nat) :=
  let P := fun x => ¬ Hit X f x
  if i < card Z P then atIdx Z.total P i + 1 else 0

theorem omitted_bd {f} (small : Z.n < t) (i) (_ : i < 3) : omitted Z X f i < t+1 := by
  unfold omitted; dsimp only; split
  · rename_i hi; have := (idx_spec hi).1
    unfold Tree.total at this ⊢; omega
  · omega

theorem omitted_iff {f} (m : Map X Z f) (small : Z.total ≤ X.total+3) {x} (hx : x ≤ Z.n) :
    ¬Hit X f x ↔ ∃ i, i<3 ∧ omitted Z X f i = x+1 := by
  let P := fun y => ¬Hit X f y
  have a := count_split Z.total (fun _ => True) (Hit X f)
  simp only [true_and,count_all] at a
  have b := m.range_count
  change Z.total = count Z.total (Hit X f) + count Z.total P at a
  have le : count Z.total P ≤ 3 := by unfold card at b; omega
  constructor
  · intro no
    obtain ⟨i,hi,e⟩ := idx_onto (P:=P) (n:=Z.total) (Nat.lt_succ_of_le hx) no
    refine ⟨i,by omega,?_⟩
    change (if i < count Z.total P then atIdx Z.total P i+1 else 0) = x+1
    rw [if_pos hi,e]
  · rintro ⟨i,_,e⟩
    unfold omitted at e; dsimp only at e
    split at e
    · rename_i h; have eq := Nat.add_right_cancel e
      rw [← eq]; exact (idx_spec h).2
    · omega

theorem omitted_same {f g} (a : Map X Z f) (b : Map Y Z g)
    (u : Z.total ≤ X.total+3) (v : Z.total ≤ Y.total+3)
    (r : ∀ i, i<3 → omitted Z X f i = omitted Z Y g i) : X ≼ Y := by
  apply a.factor b
  intro x h y
  apply byContradiction; intro no
  obtain ⟨i,l,q⟩ := (omitted_iff b v h).mp no
  exact (omitted_iff a u h).mpr ⟨i,l,(r i l).trans q⟩ y

def options (t : Nat) := (t+1)^3*t^7

theorem Rare.codes (h : Rare z t X) (nz : ¬Pure z X) :
    ∃ code : Tree → Nat, (∀ Y, Y ≼ X → Y.total+3 ≤ t → code Y < options t) ∧
    ∀ Y Z, Y ≼ X → Z ≼ X → Y.total+3 ≤ t → Z.total+3 ≤ t → code Y = code Z → Y ≼ Z := by
  obtain ⟨s,n,lt,bd,cover⟩ := h.cover
  have pick : ∀ Y : Tree, ∃ j f, Y ≼ X → Y.total+3 ≤ t →
      j<n ∧ Map Y (s j) f ∧ (s j).total ≤ Y.total+3 := by
    intro Y
    by_cases y : Y ≼ X ∧ Y.total+3 ≤ t
    · obtain ⟨V,r,e,l⟩ := enlarge nz y.1 y.2
      obtain ⟨j,b,w,q⟩ := cover V r
      obtain ⟨f,i,d,c,m⟩ := e.trans w
      have := q.size
      exact ⟨j,f,fun _ _ => ⟨b,⟨i,d,c,m⟩,by unfold Tree.total at *; omega⟩⟩
    exact ⟨0,id,fun a b => False.elim (y ⟨a,b⟩)⟩
  let j := fun Y => choose (pick Y)
  let f := fun Y => choose (choose_spec (pick Y))
  have a : ∀ Y, Y ≼ X → Y.total+3 ≤ t →
      j Y < n ∧ Map Y (s (j Y)) (f Y) ∧ (s (j Y)).total ≤ Y.total+3 :=
    fun Y => choose_spec (choose_spec (pick Y))
  let data := fun Y => omitted (s (j Y)) Y (f Y)
  have r : ∀ Y, Y ≼ X → Y.total+3 ≤ t → ∀ i, i < 3 → data Y i < t+1 :=
    fun Y e l => omitted_bd (bd _ (a Y e l).1)
  refine ⟨fun Y => (t+1)^3*j Y + digits (t+1) (data Y) 3,?_,?_⟩
  · exact fun Y e l => pack_lt (Nat.lt_trans (a _ e l).1 lt) (digits_lt (r Y e l))
  · intro Y Z e g u v eq
    obtain ⟨i,k⟩ := pack_eq (digits_lt (r Y e u)) (digits_lt (r Z g v)) eq
    have bit := digits_eq (r Y e u) (r Z g v) k
    obtain ⟨_,m,w⟩ := a _ e u
    obtain ⟨_,p,q⟩ := a _ g v
    unfold data at bit; rw [i] at m w bit
    exact omitted_same m p w q bit

theorem Rare.limit (h : Rare z t X) (nz : ¬Pure z X)
    {l} (s : Seq) (ok : ∀ i, i < l → s i ≼ X ∧ (s i).total+3 ≤ t)
    (inj : ∀ i j, i < l → j < l → Same (s i) (s j) → i=j) : l ≤ options t := by
  obtain ⟨code,bd,back⟩ := h.codes nz
  apply pigeon (fun i => code (s i)) (fun i a => bd _ (ok i a).1 (ok i a).2)
  intro i j a b e
  exact inj i j a b ⟨back _ _ (ok i a).1 (ok j b).1 (ok i a).2 (ok j b).2 e,
    back _ _ (ok j b).1 (ok i a).1 (ok j b).2 (ok i a).2 e.symm⟩
end Tree3

-- Tree3.Mutual
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}

def Iso (U V : T) := U ⊑ₜ V ∧ V ⊑ₜ U
theorem Iso.size (p : Iso U V) : mass U = mass V := Nat.le_antisymm p.1.size p.2.size
theorem Iso.sym (p : Iso U V) : Iso V U := ⟨p.2,p.1⟩
theorem Iso.trans (p : Iso U V) (q : Iso V W) : Iso U W :=
  ⟨p.1.trans q.1,q.2.trans p.2⟩

theorem close_cycle (f : Fin n → Fin n) (inj : ∀ i j, f i=f j → i=j)
    (h : ∀ i, a i ⊑ₜ a (f i)) (i : Fin n) : a (f i) ⊑ₜ a i := by
  let r := fun j : Nat => Nat.rec (motive:=fun _ => Fin n) i (fun _ k => f k) j
  have step : ∀ j, r (j+1)=f (r j) := fun _ => rfl
  have inc : ∀ k, a (f i) ⊑ₜ a (r (k+1)) := by
    intro k; induction k with
    | zero => exact Sub.refl _
    | succ k ih => exact ih.trans (h _)
  apply byContradiction
  intro no
  have back : ∀ x y, x < y → r x ≠ r y := by
    intro x; induction x with
    | zero =>
      rintro (_|y) b eq
      · omega
      have v := inc y; rw [← eq] at v; exact no v
    | succ x ih =>
      rintro (_|y) b eq
      · omega
      rw [step,step] at eq; exact ih y (by omega) (inj _ _ eq)
  have u := fin_le (n:=n+1) (fun k => r k.val) (by
    intro x y e
    by_cases v : x.val < y.val
    · exact False.elim (back _ _ v e)
    by_cases w : y.val < x.val
    · exact False.elim (back _ _ w e.symm)
    exact Fin.ext (by omega))
  omega

theorem Iso.children (p : Iso (bud c a) (bud d b)) :
    c=d ∧ n=m ∧ Pairs Iso a b := by
  obtain ⟨e,f,u,h⟩ := link_only p.1 (Nat.le_of_eq p.size.symm)
  obtain ⟨_,g,v,l⟩ := link_only p.2 (Nat.le_of_eq p.size)
  refine ⟨e,Nat.le_antisymm (fin_le f u) (fin_le g v),f,u,?_⟩
  intro i
  have r := close_cycle (a:=a) (fun j => g (f j)) (fun i j e => u i j (v _ _ e))
    (fun j => (h j).trans (l _)) i
  exact ⟨h i,(l _).trans r⟩

theorem Iso.child (p : Iso (bud c a) (bud d b)) (i) : ∃ j, Iso (a i) (b j) := by
  obtain ⟨f,_,h⟩ := p.children.2.2; exact ⟨_,h i⟩

theorem bit_ext {x y} (hx : x < 2^K) (hy : y < 2^K)
    (h : ∀ i, i<K → x.testBit i = y.testBit i) : x=y := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases b : i<K
  · exact h i b
  have p := Nat.pow_le_pow_right (by decide : 0<2) (show K ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy p)]

/-- All bit patterns of length K must not occur as small subtrees. -/
def Limited (K L : Nat) (V : T) : Prop :=
  ∀ f : Nat → T, (∀ i, i<2^K → f i ⊑ₜ V ∧ mass (f i) ≤ L) →
    (∀ i j, i<2^K → j<2^K → Iso (f i) (f j) → i=j) → False

theorem Limited.down (h : Limited K L V) (e : U ⊑ₜ V) : Limited K L U :=
  fun f a b => h f (fun i l => ⟨(a i l).1.trans e,(a i l).2⟩) b

theorem limited_of_rare (x : Real U X) (h : Rare z t X) (nz : ¬Pure z X)
    (big : options t < 2^K) (size : L+3 ≤ t) : Limited K L U := by
  intro f v i
  have r := h.limit nz (l:=2^K) (fun l => tree (f l))
    (fun j hj => ⟨(v j hj).1.back (realizes _) x,by
      rw [(realizes _).size]; have := (v j hj).2; omega⟩)
    (fun j k a b q => i j k a b ⟨q.1,q.2⟩)
  omega
end Tree3.Rose

-- Tree3.Forks
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}

def root : T → Colour
  | bud c _ => c

theorem at_root (U : T) : single (root U) ⊑ₜ U := by
  cases U with
  | bud c a =>
    exact link rfl ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

def tooth (c d : Colour) (u : Bool) (U : T) :=
  if u then bud c (fun i : Fin 2 => if i.val=0 then U else single d) else unary c U

theorem tooth_size (c d u U) : mass (tooth c d u U) ≤ mass U + 2 := by
  unfold tooth; split
  · rw [mass,total,total,total]
    change mass U + (mass (single d)+0) + 1 ≤ _
    rw [single_mass]; omega
  rw [unary_mass]; omega

theorem tooth_match {x y} (h : Iso (tooth c d x U) (tooth c d y V)) :
    x=y ∧ Iso U V := by
  cases x <;> cases y
  · obtain ⟨_,e⟩ := h.child 0; exact ⟨rfl,e⟩
  · have := h.children.2.1; omega
  · have := h.children.2.1; omega
  · refine ⟨rfl,?_⟩
    obtain ⟨f,inj,r⟩ := h.children.2.2
    have a := r 0
    change Iso U (if (f 0).val=0 then V else single d) at a
    split at a
    · exact a
    · have b := r 1
      change Iso (single d) (if (f 1).val=0 then V else single d) at b
      have ne : (f 0).val ≠ (f 1).val := fun e => (by decide : (0 : Fin 2) ≠ 1)
        (inj 0 1 (Fin.ext e))
      rw [if_pos (by omega)] at b; exact a.trans b

theorem tooth_sub {i : Fin n} (e : U ⊑ₜ a i) {j : Fin n} (ne : i ≠ j) (x : Bool) :
    tooth c (root (a j)) x U ⊑ₜ bud c a := by
  unfold tooth; split
  · refine link rfl ⟨fun l : Fin 2 => if l.val=0 then i else j,?_,?_⟩
    · intro v w r
      dsimp only at r; apply Fin.ext; split at r <;> split at r <;> first | omega | contradiction
    · intro v; dsimp only; split
      · exact e
      · exact at_root _
  exact link rfl ⟨fun _ => i,fun k l _ => Fin.ext (by omega),fun _ => e⟩

def Budget : T → Nat → Prop
  | @bud _ n a, k => ∀ i, ∃ q, q + (if 2 ≤ n then 1 else 0) ≤ k ∧ Budget (a i) q

def Combs (U : T) (k : Nat) := ∃ f : Nat → T,
    (∀ i, f i ⊑ₜ U ∧ mass (f i) ≤ 2*k+1) ∧
    ∀ x y, Iso (f x) (f y) → ∀ i, i<k → x.testBit i = y.testBit i

theorem get_combs (U : T) (k) : Budget U k ∨ Combs U (k+1) := by
  induction U generalizing k with
  | @bud c n a ih =>
    by_cases t : Budget (bud c a) k
    · exact Or.inl t
    rw [Budget] at t
    obtain ⟨i,miss⟩ := Classical.not_forall.mp t
    right
    by_cases h : 2 ≤ n
    · have w : Combs (a i) k := by
        cases k with
        | zero =>
          exact ⟨fun _ => single (root (a i)),fun _ => ⟨at_root _,by rw [single_mass]; omega⟩,
            fun _ _ _ _ hi => False.elim (by omega)⟩
        | succ k => exact (ih i k).resolve_left (fun r => miss ⟨k,by rw [if_pos h]; omega,r⟩)
      obtain ⟨f,ok,read⟩ := w
      obtain ⟨j,ne⟩ : ∃ j : Fin n, i ≠ j := by
        by_cases e : i.val=0
        · exact ⟨⟨1,by omega⟩,by intro q; have := congrArg Fin.val q; simp at this; omega⟩
        · exact ⟨⟨0,by omega⟩,fun q => e (congrArg Fin.val q)⟩
      refine ⟨fun x => tooth c (root (a j)) (x.testBit k) (f x),?_,?_⟩
      · intro x
        exact ⟨tooth_sub (ok x).1 ne _,Nat.le_trans (tooth_size _ _ _ _)
          (by have := (ok x).2; omega)⟩
      intro x y e u b
      obtain ⟨r,s⟩ := tooth_match e
      by_cases l : u=k
      · rwa [l]
      exact read x y s _ (by omega)
    obtain ⟨f,g,v⟩ := (ih i k).resolve_left (fun r => miss ⟨k,by rw [if_neg h]; omega,r⟩)
    exact ⟨f,fun x => ⟨(g x).1.trans (child _ _ i),(g x).2⟩,v⟩

theorem Limited.forks (h : Limited K L U) (p : 0<K) (room : 2*K+1 ≤ L) :
    Budget U (K-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
  rcases get_combs U k with e|⟨f,g,v⟩
  · exact e
  · exact False.elim (h f (fun i _ => ⟨(g i).1,Nat.le_trans (g i).2 room⟩)
      (fun i j a b r => bit_ext a b (v i j r)))
end Tree3.Rose

-- Tree3.Crown
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}

def cons {α : Type} (x : α) (a : Fin n → α) : Fin (n+1) → α := Fin.cases x a
theorem cn0 {α : Type} (x : α) (a : Fin n → α) : cons x a 0 = x := rfl
theorem cn1 {α : Type} (x : α) (a : Fin n → α) (i) : cons x a i.succ = a i := rfl

theorem PairSkip {a : Fin (n+1) → T} (h : Pairs Sub b (fun i : Fin n => a i.succ)) :
    Pairs Sub b a := by
  obtain ⟨f,inj,g⟩ := h
  exact ⟨fun i => (f i).succ,fun i j e => inj i j (Fin.succ_inj.mp e),g⟩

theorem PairKeep {a : Fin (n+1) → T} (p : U ⊑ₜ a 0)
    (h : Pairs Sub b (fun i : Fin n => a i.succ)) : Pairs Sub (cons U b) a := by
  obtain ⟨f,inj,g⟩ := h
  refine ⟨cons 0 (fun i => (f i).succ),?_,?_⟩
  · intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rename_i j; exact False.elim (Fin.succ_ne_zero (f j) e.symm)
    · rename_i i; exact False.elim (Fin.succ_ne_zero (f i) e)
    · rename_i i j; exact congrArg Fin.succ (inj i j (Fin.succ_inj.mp e))
  · intro i; cases i using Fin.cases with
    | zero => exact p
    | succ i => exact g i

theorem prune (u : 0<K) (e : K ≤ mass U) : ∃ V, V ⊑ₜ U ∧ mass V = K := by
  let X := tree U
  have c : Closed X (fun i => i=0) :=
    ⟨rfl,fun _ a => a ▸ Nat.zero_le _,by
      intro i j a b; subst i; subst j; exact X.root _ (Nat.zero_le _)⟩
  obtain ⟨Q,d,_,l⟩ := closed_grow c (m:=K)
    (Nat.le_trans count_one u) (by unfold X; rw [(realizes _).size]; exact e)
  obtain ⟨Y,r,f,_⟩ := induce d (l:=K-1) (by omega)
  obtain ⟨V,h⟩ := parse Y
  exact ⟨V,h.sub (realizes _) f,by rw [← h.size]; unfold Tree.total; omega⟩

def load (K : Nat) : T → Nat
  | bud c a => if 4*K ≤ mass (bud c a) then
      max 1 (total (fun i => load K (a i))) else 0

theorem loaded (u : 0 < load K U) : 4*K ≤ mass U := by
  cases U; rw [load] at u; split at u <;> omega

theorem loads (h : 4*K ≤ mass (bud c a)) :
    total (fun i => load K (a i)) ≤ load K (bud c a) := by
  rw [load,if_pos h]; omega

def Spectrum (K j : Nat) : T → Prop
  | bud c a => if mass (bud c a) ≤ 4*K then mass (bud c a) = j
    else ∃ i, Spectrum K j (a i)

theorem Iso.spec (e : Iso U V) {j} (v : Spectrum K j U) : Spectrum K j V := by
  induction U generalizing V with
  | bud c a ih =>
    cases V with
    | bud d b =>
      rw [Spectrum,e.size] at v
      rw [Spectrum]
      split
      · rename_i p; rwa [if_pos p] at v
      · rename_i p; rw [if_neg p] at v
        obtain ⟨i,x⟩ := v
        obtain ⟨k,h⟩ := e.child i
        exact ⟨k,ih i h x⟩

def Band (u : Nat → Nat) (o r j : Nat) :=
  ∃ i, o ≤ i ∧ i < o+r ∧ u i = j

def Piece (K : Nat) (u : Nat → Nat) (o r : Nat) (U : T) :=
  2*K < mass U ∧ mass U + 1 ≤ (4*K+1)*r ∧
  ∀ j, Spectrum K j U ↔ Band u o r j

def Woods (K : Nat) (u : Nat → Nat) (o r : Nat) (b : Fin m → T) :=
  (∀ i, 2*K < mass (b i)) ∧
  total (fun i => mass (b i)) + m ≤ (4*K+1)*r ∧
  (∀ j, (∃ i, Spectrum K j (b i)) ↔ Band u o r j)

theorem woods_join {u o v r} (x : Piece K u o v U) (y : Woods K u (o+v) r b) :
    Woods K u o (v+r) (cons U b) := by
  refine ⟨?_,?_,?_⟩
  · intro i; cases i using Fin.cases with
    | zero => exact x.1
    | succ i => exact y.1 i
  · rw [total,Nat.mul_add]; change mass U + total (fun i => mass (b i)) + (m+1) ≤ _
    have := x.2.1; have := y.2.1; omega
  intro j; constructor
  · rintro ⟨i,d⟩
    cases i using Fin.cases with
    | zero =>
      obtain ⟨k,p,q,g⟩ := (x.2.2 j).mp d
      exact ⟨k,p,by omega,g⟩
    | succ i =>
      obtain ⟨k,p,q,g⟩ := (y.2.2 j).mp ⟨i,d⟩
      exact ⟨k,by omega,by omega,g⟩
  · rintro ⟨k,p,q,g⟩
    by_cases i : k < o+v
    · exact ⟨0,(x.2.2 j).mpr ⟨k,p,i,g⟩⟩
    obtain ⟨l,h⟩ := (y.2.2 j).mpr ⟨k,by omega,by omega,g⟩
    exact ⟨l.succ,h⟩

def GoodPieces (K : Nat) (u : Nat → Nat) (U : T) := ∀ r o, 0<r → r ≤ load K U →
  ∃ V, V ⊑ₜ U ∧ Piece K u o r V

theorem take_woods {u} (g : ∀ i, GoodPieces K u (a i)) (o r)
    (b : r ≤ total (fun i => load K (a i))) :
    ∃ m, ∃ f : Fin m → T, Pairs Sub f a ∧ Woods K u o r f := by
  induction n generalizing r o with
  | zero =>
    rw [total] at b
    refine ⟨0,Fin.elim0,⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,
      fun i => Fin.elim0 i, Nat.zero_le _,?_⟩
    intro j; constructor
    · rintro ⟨i,_⟩; exact Fin.elim0 i
    · rintro ⟨i,p,q,_⟩; omega
  | succ n ih =>
    rw [total] at b
    let v := min r (load K (a 0))
    have sz : r-v ≤ total (fun i : Fin n => load K (a i.succ)) := by unfold v; omega
    obtain ⟨m,f,h,w⟩ := ih (a:=fun i => a i.succ) (fun i => g i.succ) (o+v) (r-v) sz
    by_cases p : v=0
    · rw [p,Nat.add_zero,Nat.sub_zero] at w
      exact ⟨m,f,PairSkip h,w⟩
    obtain ⟨V,d,z⟩ := g 0 v o (by omega) (Nat.min_le_right _ _)
    have l := woods_join z w
    rw [Nat.add_sub_of_le (show v ≤ r from Nat.min_le_left _ _)] at l
    exact ⟨m+1,cons V f,PairKeep d h,l⟩

theorem good_pieces {u : Nat → Nat} (lo : ∀ i, 2*K < u i) (hi : ∀ i, u i ≤ 4*K)
    (U) : GoodPieces K u U := by
  induction U with
  | bud c a ih =>
    intro r o p q
    have big := loaded (Nat.lt_of_lt_of_le p q)
    by_cases e : r=1
    · subst r
      obtain ⟨V,v,s⟩ := prune (show 0 < u o by have := lo o; omega) (Nat.le_trans (hi o) big)
      refine ⟨V,v,by rw [s]; apply lo,by rw [s,Nat.mul_one]; have := hi o; omega,?_⟩
      intro j; cases V with
      | bud d f =>
        rw [Spectrum,s,if_pos (hi o)]
        constructor
        · exact fun h => ⟨o,by omega,by omega,h⟩
        rintro ⟨i,v,w,t⟩; rwa [show o=i by omega]
    rw [load,if_pos big] at q
    obtain ⟨m,b,h,y⟩ := take_woods ih o r (by omega)
    cases m with
    | zero =>
      obtain ⟨i,_⟩ := (y.2.2 (u o)).mpr ⟨o,by omega,by omega,rfl⟩
      exact Fin.elim0 i
    | succ m =>
      cases m with
      | zero =>
        obtain ⟨f,_,t⟩ := h
        refine ⟨b 0,(t 0).trans (child c a _),y.1 _,?_,?_⟩
        · have l := y.2.1; rw [total,total,Nat.add_zero] at l; exact l
        intro j; rw [← y.2.2]
        exact ⟨fun r => ⟨0,r⟩,by rintro ⟨i,r⟩; rwa [show (0:Fin 1)=i by apply Fin.ext; simp]⟩
      | succ m =>
        have l : 4*K < mass (bud c b) := by
          rw [mass,total,total]
          have := y.1 0; have := y.1 (Fin.succ 0)
          omega
        refine ⟨bud c b,link rfl h,by omega,?_,?_⟩
        · rw [mass]; have := y.2.1; omega
        · intro j; rw [Spectrum,if_neg (Nat.not_le_of_gt l)]; exact y.2.2 j

def tagSize (K x i : Nat) := 2*K + 2*(i%K) + 1 + (if x.testBit i then 1 else 0)

theorem Limited.width (h : Limited K L U) (p : 0<K) (room : (4*K+1)*K ≤ L) :
    load K U < K := by
  apply Nat.lt_of_not_ge; intro no
  have lo : ∀ x i, 2*K < tagSize K x i := by intros; unfold tagSize; split <;> omega
  have hi : ∀ x i, tagSize K x i ≤ 4*K := by
    intro x i; have := Nat.mod_lt i p; unfold tagSize; split <;> omega
  have pick := fun x => good_pieces (lo x) (hi x) U K 0 p no
  let f := fun x => choose (pick x)
  have sp : ∀ x, f x ⊑ₜ U ∧ Piece K (tagSize K x) 0 K (f x) :=
    fun x => choose_spec (pick x)
  apply h f (fun i _ => ⟨(sp i).1,by have := (sp i).2.2.1; omega⟩)
  intro x y a b e
  apply bit_ext a b
  intro i l
  have v := (sp x).2.2.2 (tagSize K x i)
  have d := e.spec (v.mpr ⟨i,Nat.zero_le _,by omega,rfl⟩)
  obtain ⟨j,_,q,r⟩ := ((sp y).2.2.2 _).mp d
  have jj : j<K := by omega
  unfold tagSize at r
  rw [Nat.mod_eq_of_lt jj,Nat.mod_eq_of_lt l] at r
  have eq : j=i := by split at r <;> split at r <;> omega
  subst j
  cases u : x.testBit i <;> cases w : y.testBit i <;> simp_all only [if_true,if_false,Bool.false_eq_true]
  all_goals omega

end Tree3.Rose

-- Tree3.Types
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}

theorem select_branches (a : Fin n → T) (p : Fin n → Prop) :
    ∃ m, ∃ f : Fin m → T, Pairs Sub f a ∧
      (∀ j, ∃ i, p i ∧ f j = a i) ∧ (∀ i, p i → ∃ j, f j = a i) ∧ m ≤ n := by
  induction n with
  | zero =>
    exact ⟨0,Fin.elim0,⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i,Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨m,b,e,d,r,u⟩ := ih (fun i => a i.succ) (fun i => p i.succ)
    by_cases h : p 0
    · refine ⟨m+1,cons (a 0) b,PairKeep (Sub.refl _) e,?_,?_,by omega⟩
      · intro j; cases j using Fin.cases with
        | zero => exact ⟨0,h,rfl⟩
        | succ j =>
          obtain ⟨i,t,s⟩ := d j; exact ⟨i.succ,t,s⟩
      · intro i; cases i using Fin.cases with
        | zero => exact fun _ => ⟨0,rfl⟩
        | succ i => intro t; obtain ⟨j,q⟩ := r i t; exact ⟨j.succ,q⟩
    · refine ⟨m,b,PairSkip e,?_,?_,by omega⟩
      · intro j; obtain ⟨i,t,s⟩ := d j; exact ⟨i.succ,t,s⟩
      · intro i; cases i using Fin.cases with
        | zero => exact fun v => False.elim (h v)
        | succ i => exact r i

theorem Pairs.trans {l : Nat} {d : Fin l → T} (x : Pairs Sub a b) (y : Pairs Sub b d) :
    Pairs Sub a d := by
  obtain ⟨f,i,h⟩ := x; obtain ⟨g,j,k⟩ := y
  exact ⟨fun l => g (f l),fun u v e => i u v (j _ _ e),fun l => (h l).trans (k _)⟩

theorem total_bound (a : Fin n → T) (h : ∀ i, mass (a i) ≤ K) :
    total (fun j => mass (a j)) ≤ n*K := by
  rw [← total_const]; exact total_le h

theorem Limited.types (h : Limited K L (bud c a)) (room : K*(4*K)+1 ≤ L)
    (f : Fin K → Fin n) (small : ∀ i, mass (a (f i)) ≤ 4*K)
    (diff : ∀ i j, Iso (a (f i)) (a (f j)) → i=j) : False := by
  let g := fun i => a (f i)
  have inc : Pairs Sub g a :=
    ⟨f,fun i j e => diff i j (by rw [e]; exact ⟨Sub.refl _,Sub.refl _⟩),fun _ => Sub.refl _⟩
  have get : ∀ x : Nat, ∃ U, U ⊑ₜ bud c a ∧ mass U ≤ L ∧
      ∀ i : Fin K, x.testBit i.val = true ↔
        (∃ m, ∃ b : Fin m → T, ∃ j, U = bud c b ∧ Iso (g i) (b j)) := by
    intro x
    obtain ⟨m,b,e,d,r,u⟩ := select_branches g (fun i => x.testBit i.val = true)
    refine ⟨bud c b,link rfl (e.trans inc),?_,?_⟩
    · rw [mass]
      have l : ∀ j, mass (b j) ≤ 4*K := by
        intro j; obtain ⟨i,_,q⟩ := d j; rw [q]; exact small _
      have := total_bound b l; have := Nat.mul_le_mul_right (4*K) u; omega
    intro i; constructor
    · intro t; obtain ⟨j,q⟩ := r i t
      exact ⟨m,b,j,rfl,by rw [q]; exact ⟨Sub.refl _,Sub.refl _⟩⟩
    · rintro ⟨l,w,j,eq,v⟩
      cases eq
      obtain ⟨k,p,q⟩ := d j
      rw [q] at v; rwa [diff i k v]
  let F := fun x => choose (get x)
  have r := fun x => choose_spec (get x)
  have dir : ∀ x y, Iso (F x) (F y) → ∀ i : Fin K,
      x.testBit i.val = true → y.testBit i.val = true := by
    intro x y h i b
    obtain ⟨m,w,j,e,v⟩ := ((r x).2.2 i).mp b
    apply ((r y).2.2 i).mpr
    change F x = _ at e
    rw [e] at h
    generalize u : F y = Z at h
    cases Z with
    | bud d q =>
      obtain ⟨l,p⟩ := h.child j
      exact ⟨_,q,l,by change F y = _; rw [u,h.children.1],v.trans p⟩
  apply h F (fun i _ => ⟨(r i).1,(r i).2.1⟩)
  intro x y p q e
  apply bit_ext p q
  intro j l
  have d := dir x y e ⟨j,l⟩
  have g := dir y x e.sym ⟨j,l⟩
  dsimp only at d g
  cases h1 : x.testBit j <;> cases h2 : y.testBit j <;> rw [h1,h2] at d g <;> simp at d g ⊢
end Tree3.Rose

-- Tree3.Forest
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}

abbrev Forest := List T
variable {l r l' r' : Forest}
def Mat (l r : Forest) : Prop := Pairs Sub l.get r.get

theorem Mat.refl (l) : Mat l l := ⟨id,fun _ _ h => h,fun _ => Sub.refl _⟩
theorem Mat.trans {u} (h : Mat l r) (e : Mat r u) : Mat l u := Pairs.trans h e

theorem Mat.push (e : U ⊑ₜ V) (h : Mat l r) : Mat (U::l) (V::r) := by
  obtain ⟨f,i,x⟩ := h
  refine ⟨cons (0 : Fin (r.length+1)) (fun k => (f k).succ),?_,?_⟩
  · intro j k eq
    cases j using Fin.cases <;> cases k using Fin.cases
    · rfl
    · rename_i k; exact False.elim (Fin.succ_ne_zero (f k) eq.symm)
    · rename_i j; exact False.elim (Fin.succ_ne_zero (f j) eq)
    · rename_i j k; exact congrArg Fin.succ (i j k (Fin.succ_inj.mp eq))
  · intro j; cases j using Fin.cases with
    | zero => exact e
    | succ j => exact x j

theorem Mat.skip (V) (h : Mat l r) : Mat l (V::r) := by
  obtain ⟨f,i,x⟩ := h
  exact ⟨fun k => (f k).succ,fun j k e => i j k (Fin.succ_inj.mp e),x⟩

theorem Mat.swap (U V : T) (l : Forest) : Mat (U::V::l) (V::U::l) := by
  let f : Fin (l.length+2) → Fin (l.length+2) :=
    cons 1 (cons 0 (fun i => i.succ.succ))
  have inv : ∀ i, f (f i) = i := by
    intro i; cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  refine ⟨f,fun i j e => (inv i).symm.trans ((congrArg f e).trans (inv j)),?_⟩
  intro k; cases k using Fin.cases with
  | zero => exact Sub.refl _
  | succ k => cases k using Fin.cases <;> exact Sub.refl _

theorem Mat.perm (p : l.Perm r) : Mat l r := by
  induction p with
  | nil => exact Mat.refl _
  | cons _ _ ih => exact Mat.push (Sub.refl _) ih
  | swap => exact Mat.swap _ _ _
  | trans _ _ x y => exact x.trans y

theorem Mat.batch (e : U ⊑ₜ V) (x : ∀ A ∈ l, Iso A U) (y : ∀ B ∈ r, Iso B V)
    (v : l.length ≤ r.length) (p : Mat l' r') : Mat (l++l') (r++r') := by
  induction r generalizing l with
  | nil =>
    have := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero v)
    subst l; exact p
  | cons B r ih =>
    cases l with
    | nil => exact Mat.skip B (ih (l:=[]) (by simp)
        (fun C h => y C (List.mem_cons_of_mem B h)) (Nat.zero_le _))
    | cons A l =>
      have t := (x A (by simp)).1.trans (e.trans (y B (by simp)).2)
      exact Mat.push t (ih (fun C h => x C (List.mem_cons_of_mem A h))
        (fun C h => y C (List.mem_cons_of_mem B h)) (Nat.le_of_succ_le_succ v))

theorem Mat.to_pairs (p : Mat (List.ofFn a) (List.ofFn b)) : Pairs Sub a b := by
  have left : Pairs Sub a (List.ofFn a).get := by
    refine ⟨fun i => ⟨i.val,by simp⟩,fun i j e => ?_,?_⟩
    · have u := congrArg Fin.val e; exact Fin.ext u
    · intro i; simp only [List.get_eq_getElem,List.getElem_ofFn]; exact Sub.refl _
  have right : Pairs Sub (List.ofFn b).get b := by
    refine ⟨fun i => ⟨i.val,by exact Nat.lt_of_lt_of_eq i.isLt List.length_ofFn⟩,
      fun i j e => ?_,?_⟩
    · have u := congrArg Fin.val e; exact Fin.ext u
    · intro i; simp only [List.get_eq_getElem,List.getElem_ofFn]; exact Sub.refl _
  exact left.trans (Pairs.trans p right)

def value (f : T → Nat) (l : Forest) := (l.map f).sum
@[simp] theorem value_nil (f) : value f [] = 0 := rfl
@[simp] theorem value_cons (f U l) : value f (U::l) = f U + value f l := by simp [value]
theorem value_perm (f) (p : l.Perm r) : value f l = value f r := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [value_cons,value_cons,ih]
  | swap => simp only [value_cons]; omega
  | trans _ _ x y => exact x.trans y

theorem value_append (f) (l r) : value f (l++r) = value f l + value f r := by
  induction l with
  | nil => simp
  | cons _ l ih => rw [List.cons_append,value_cons,ih,value_cons,Nat.add_assoc]

theorem value_fn (f) (a : Fin n → T) : value f (List.ofFn a) = total (fun i => f (a i)) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [List.ofFn_succ,value_cons,total,ih]
end Tree3.Rose

-- Tree3.Stream
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}

def run (c : Colour) : Nat → T → T
  | 0, U => U
  | k+1, U => unary c (run c k U)

theorem run_sub (h : U ⊑ₜ V) (le : n ≤ m) : run c n U ⊑ₜ run c m V := by
  induction m generalizing n with
  | zero => have := Nat.eq_zero_of_le_zero le; subst n; exact h
  | succ m ih =>
    cases n with
    | zero => exact (ih (Nat.zero_le _)).trans (child c (fun _ : Fin 1 => run c m V) 0)
    | succ n => exact link rfl ⟨id,fun _ _ h => h,fun _ => ih (Nat.le_of_succ_le_succ le)⟩

abbrev Tape := List (Nat × Nat)
def cost (w : Tape) := (w.map Prod.snd).sum

inductive Item where
  | atomT : T → Item
  | many : Forest → Item
open Item

inductive Reads : Item → Tape → Prop where
  | top {c : Colour} {n} {a : Fin n → T} {w} :
    Reads (many (List.ofFn a)) w → Reads (atomT (bud c a)) ((c.val,0)::w)
  | chain {c : Colour} {n U w} :
    Reads (atomT U) w → Reads (atomT (run c n U)) ((3+c.val,n)::w)
  | nil : Reads (many []) [(6,0)]
  | seq {l left right : Forest} {A : T} {v w} :
    l.Perm ((A::left)++right) → (∀ x ∈ left, Iso x A) →
    Reads (atomT A) v → Reads (many right) w →
    Reads (many l) ((7,left.length)::(v++w))

inductive Follows : Tape → Tape → Prop where
  | nil : Follows [] []
  | cons {i j k l r} : j ≤ k → Follows l r → Follows ((i,j)::l) ((i,k)::r)

theorem Follows.head {i j k l x y} (h : Follows ((i,j)::x) ((k,l)::y)) :
    i=k ∧ j ≤ l ∧ Follows x y := by cases h; exact ⟨rfl,by assumption,by assumption⟩

def Compare : Item → Item → Prop
  | atomT U, atomT V => U ⊑ₜ V
  | many l, many r => Mat l r
  | _, _ => False

theorem Reads.compare {i j l r x y} (u : Reads i l) (v : Reads j r)
    (h : Follows (l++x) (r++y)) : Compare i j ∧ Follows x y := by
  induction u generalizing j r x y with
  | @top c n a w _ ih =>
    cases v with
    | @top d m b z q =>
      have e := h.head
      have k := ih q e.2.2
      exact ⟨link (Fin.ext e.1) (Mat.to_pairs k.1),k.2⟩
    | _ => have := h.head.1; omega
  | @chain c n U w _ ih =>
    cases v with
    | @chain d m V z q =>
      have e := h.head
      have eq : c=d := Fin.ext (Nat.add_left_cancel e.1); subst d
      have k := ih q e.2.2
      exact ⟨run_sub k.1 e.2.1,k.2⟩
    | _ => have := h.head.1; omega
  | nil =>
    cases v with
    | nil => exact ⟨Mat.refl _,h.head.2.2⟩
    | _ => have := h.head.1; omega
  | @seq l left right A tape w p q _ _ ih₁ ih₂ =>
    cases v' : j with
    | atomT J =>
      subst j; cases v with
      | _ => have := h.head.1; omega
    | many R =>
      subst j; cases v with
      | nil => have := h.head.1; omega
      | @seq _ l' r' B a b d t u z =>
        have e := h.head
        have f : Follows ((tape++w)++x) ((a++b)++y) := e.2.2
        rw [List.append_assoc,List.append_assoc] at f
        have g := ih₁ u f
        have k := ih₂ z g.2
        have m := Mat.batch (l:=left) (r:=l') (l':=right) (r':=r') g.1 q t e.2.1 k.1
        exact ⟨(Mat.perm p).trans ((Mat.push g.1 m).trans (Mat.perm d.symm)),k.2⟩

theorem read_back {l r} (u : Reads (atomT U) l) (v : Reads (atomT V) r)
    (h : Follows l r) : U ⊑ₜ V :=
  (u.compare (x:=[]) (y:=[]) v (by simpa)).1
end Tree3.Rose

-- Tree3.Write
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}

open Item
def Fit (U : T) (l : Nat) := ∃ w : Tape, Reads (atomT U) w ∧ cost w ≤ mass U ∧ w.length + 1 ≤ l
def Store (l : Forest) (k : Nat) := ∃ w : Tape, Reads (many l) w ∧ cost w ≤ value mass l ∧ w.length ≤ k+1
variable {l r xs : Forest}

theorem Fit.weaken (h : Fit U K) (v : K ≤ L) : Fit U L := by
  obtain ⟨w,a,b,d⟩ := h; exact ⟨w,a,b,Nat.le_trans d v⟩

theorem write_node (h : Store (List.ofFn a) K) : Fit (bud c a) (K+3) := by
  obtain ⟨w,d,b,l⟩ := h
  refine ⟨_,Reads.top d,?_,by simp; omega⟩
  rw [value_fn] at b
  simp [cost,mass] at b ⊢; omega

theorem write_nil : Store [] 0 := ⟨_,Reads.nil,Nat.le_refl _,Nat.le_refl _⟩

theorem count_cost (l : Forest) : l.length ≤ value mass l := by
  induction l with
  | nil => simp
  | cons x l ih => rw [value_cons,List.length_cons]; have := positive x; omega
theorem sum_app (l r : List Nat) : (l++r).sum = l.sum+r.sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Nat.add_assoc]


theorem write_seq (p : l.Perm ((U::xs)++r)) (q : ∀ A ∈ xs, Iso A U)
    (f : Fit U K) (g : Store r L) : Store l (K+L) := by
  obtain ⟨v,x,b,h⟩ := f; obtain ⟨w,y,d,j⟩ := g
  refine ⟨_,Reads.seq p q x y,?_,by simp; omega⟩
  rw [value_perm mass p,value_append,value_cons]
  have := count_cost xs
  simp [cost,sum_app] at b d ⊢; omega

theorem plain (U) : Fit U (3*mass U) := by
  induction U with
  | bud c a ih =>
    have use : ∀ l : Forest, (∀ V ∈ l, Fit V (3*mass V)) → Store l (3*value mass l) := by
      intro l; induction l with
      | nil => exact fun _ => write_nil
      | cons V l r =>
        intro h
        rw [value_cons,Nat.mul_add]
        exact write_seq (xs:=[]) (List.Perm.refl _) (by simp)
          (h _ (by simp)) (r (fun B e => h B (List.mem_cons_of_mem V e)))
    have d := use (List.ofFn a) (by
      intro V e; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp e; exact ih i)
    apply (write_node (c:=c) d).weaken
    rw [value_fn,mass,Nat.mul_succ]; omega

theorem collect (U : T) (l : Forest) :
    ∃ x r : Forest, l.Perm (x++r) ∧ (∀ V ∈ x, Iso V U) ∧ ∀ V ∈ r, ¬Iso V U := by
  induction l with
  | nil => exact ⟨[],[],List.Perm.refl _,by simp,by simp⟩
  | cons V l ih =>
    obtain ⟨x,r,p,q,d⟩ := ih
    by_cases v : Iso V U
    · exact ⟨V::x,r,p.cons _,by simp [v]; exact q,d⟩
    exact ⟨x,V::r,(p.cons _).trans List.perm_middle.symm,q,by simp [v]; exact d⟩

def TypesIn (K : Nat) (a : Fin n → T) (l : Forest) : Prop :=
  (∀ i, a i ∈ l ∧ mass (a i) < 4*K) ∧ ∀ i j, Iso (a i) (a j) → i=j

theorem TypesIn.add (p : l.Perm ((U::xs)++r)) (q : ∀ V ∈ r, ¬ Iso V U)
    (u : mass U < 4*K) (h : TypesIn K a r) : TypesIn K (cons U a) l := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨p.mem_iff.mpr (by rw [cn0]; simp),u⟩
    | succ i => exact ⟨p.mem_iff.mpr (List.mem_append_right _ (h.1 i).1),(h.1 i).2⟩
  · intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rename_i j; exact False.elim (q _ (h.1 j).1 e.sym)
    · rename_i i; exact False.elim (q _ (h.1 i).1 e)
    · rename_i i j; exact congrArg Fin.succ (h.2 i j e)

theorem compress_forest (K) (f : T → Nat) (l : Forest)
    (ok : ∀ U ∈ l, 4*K ≤ mass U → Fit U (f U)) :
    ∃ n, ∃ a : Fin n → T, TypesIn K a l ∧ Store l (value f l + n*(12*K)) := by
  match l with
  | [] => exact ⟨0,Fin.elim0,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,by simpa using write_nil⟩
  | U::l =>
    by_cases b : 4*K ≤ mass U
    · obtain ⟨n,a,h,r⟩ := compress_forest K f l (fun V p => ok V (List.mem_cons_of_mem U p))
      refine ⟨n,a,⟨fun i => ⟨List.mem_cons_of_mem U (h.1 i).1,(h.1 i).2⟩,h.2⟩,?_⟩
      rw [value_cons,Nat.add_assoc]
      exact write_seq (xs:=[]) (List.Perm.refl _) (by simp) (ok _ (by simp) b) r
    · obtain ⟨xs,r,p,q,d⟩ := collect U l
      have len := p.length_eq; rw [List.length_append] at len
      have sub : ∀ V ∈ r, V ∈ U::l := fun V v =>
        List.mem_cons_of_mem U (p.mem_iff.mpr (List.mem_append_right _ v))
      obtain ⟨n,a,h,j⟩ := compress_forest K f r (fun V v => ok V (sub V v))
      have z : (U::l).Perm ((U::xs)++r) := p.cons U
      refine ⟨n+1,_,TypesIn.add z d (by omega) h,?_⟩
      have u : Fit U (12*K) := (plain U).weaken (by omega)
      obtain ⟨w,rw,cw,lw⟩ := write_seq z q u j
      refine ⟨w,rw,cw,?_⟩
      rw [value_perm f z,value_append,Nat.succ_mul]; omega
termination_by l.length
decreasing_by
  · simp
  · simp only [List.length_cons]; have u := p.length_eq; rw [List.length_append] at u; omega
end Tree3.Rose

-- Tree3.Compact
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}

def Changes : T → Nat → Prop
  | bud c a, k => ∀ i, ∃ q, q+(if root (a i) = c then 0 else 1) ≤ k ∧ Changes (a i) q

theorem Mono.col (e : Mono c U) : root U = c := by cases U; exact e.head

theorem Mono.steady (e : Mono c U) : Changes U 0 := by
  induction U with
  | bud d f ih =>
    rw [Changes]; intro i
    have h := e.down (child d f i)
    exact ⟨0,by rw [if_pos (h.col.trans e.head.symm)]; omega,ih i h⟩

theorem Scheme.changes {s : Scheme t} (ok : s.Ok U) : Changes U 2 := by
  have aux : (root U = s.out ∧ Changes U 2) ∨ Changes U 1 := by
    induction U with
    | @bud d n f ih =>
      rw [Scheme.Ok] at ok; split at ok
      · right; rw [Changes]; intro i
        exact ⟨0,by split <;> omega,(ok.2 i).1.steady⟩
      · rename_i e
        have x : d=s.out := by apply byContradiction; exact fun h => e (Or.inl h)
        left; refine ⟨x,?_⟩; rw [Changes]; intro i
        rcases ih i (ok.2 i) with ⟨v,w⟩|w
        · exact ⟨2,by rw [if_pos (v.trans x.symm)]; omega,w⟩
        exact ⟨1,by split <;> omega,w⟩
  rcases aux with ⟨_,h⟩|h
  · exact h
  cases U; rw [Changes] at h ⊢; intro i
  obtain ⟨j,d,p⟩ := h i; exact ⟨j,by omega,p⟩

def HeadFit (U : T) (l : Nat) := ∃ n V k, U = run (root U) n V ∧ Fit V k ∧ k+1 ≤ l

theorem HeadFit.fit (h : HeadFit U K) : Fit U K := by
  obtain ⟨n,V,k,e,⟨w,a,b,l⟩,u⟩ := h
  have eq : ∀ n c, mass (run c n V) = mass V+n := by
    intro n c; induction n with
    | zero => rfl
    | succ n ih => rw [run,unary_mass,ih,Nat.add_assoc]
  generalize t : root U = c at e
  subst U
  refine ⟨_,Reads.chain a,?_,by simp; omega⟩
  rw [eq]; simp [cost] at b ⊢; omega

theorem Fit.head (h : Fit U K) (a : K+1 ≤ L) : HeadFit U L := ⟨0,U,K,rfl,h,a⟩

theorem HeadFit.push (h : HeadFit U K)
    (a : K+(if root U = c then 0 else 1) ≤ L) : HeadFit (unary c U) L := by
  split at a
  · rename_i v
    obtain ⟨n,V,k,e,p,q⟩ := h
    rw [v] at e
    exact ⟨n+1,V,k,congrArg (unary c) e,p,by omega⟩
  exact ⟨1,U,K,rfl,h.fit,a⟩

theorem type_bound (h : Limited K L (bud c a)) (room : K*(4*K)+1 ≤ L)
    (r : TypesIn K b (List.ofFn a)) : m ≤ K := by
  apply Nat.le_of_not_lt; intro lt
  let j := fun i : Fin K => (⟨i.val,by omega⟩ : Fin m)
  have s := fun i => List.mem_ofFn.mp (r.1 (j i)).1
  let f := fun i => choose (s i)
  have e : ∀ i, a (f i) = b (j i) := fun i => choose_spec (s i)
  apply h.types room f
  · intro i; rw [e]; exact Nat.le_of_lt (r.1 _).2
  · intro x y g; rw [e,e] at g
    have d := congrArg Fin.val (r.2 _ _ g); exact Fin.ext d

def base (K) := K*(12*K)+5
def rate (K p q : Nat) := base K * (p+1) + q
theorem rate_mono {p q v w} (a : p ≤ v) (b : q ≤ w) : rate K p q ≤ rate K v w :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ a)) b

theorem compact (h : Limited K L U) (room : K*(4*K)+1 ≤ L) (pos : 0<K)
    {p q} (f : Budget U p) (r : Changes U q) (big : 4*K ≤ mass U) :
    HeadFit U (rate K p q * load K U) := by
  induction U generalizing p q with
  | @bud c n a ih =>
    have l : 1 ≤ load K (bud c a) := by rw [load,if_pos big]; omega
    have s := loads big
    have c1 : base K ≤ rate K p q := Nat.le_trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_add_right _ q)
    have c2 := Nat.le_mul_of_pos_right (rate K p q) l
    rw [Budget] at f; rw [Changes] at r
    have all : ∀ i, Limited K L (a i) := fun i => h.down (child _ _ _)
    by_cases o : n=1
    · subst n
      have eq : bud c a = unary c (a 0) := by
        have z : a = fun _ => a 0 := funext (fun i => congrArg a (Fin.ext (by simp)))
        exact congrArg (fun v => bud c v) z
      by_cases full : 4*K ≤ mass (a 0)
      · obtain ⟨v,d,e⟩ := f 0; obtain ⟨w,u,t⟩ := r 0
        have use := ih 0 (all 0) e t full
        let delta := if root (a 0)=c then 0 else 1
        have m : rate K v w + delta ≤ rate K p q := by
          unfold rate; rw [Nat.add_assoc]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) u
        rw [total,total,Nat.add_zero] at s
        have next := Nat.mul_le_mul m s
        rw [Nat.add_mul] at next
        have hd := Nat.le_mul_of_pos_right delta (show 0 < load K (a 0) by generalize a 0 = V at full ⊢; cases V; rw [load,if_pos full]; omega)
        apply Eq.mpr (congrArg (fun U => HeadFit U (rate K p q * load K (bud c a))) eq)
        exact use.push (by change _ + delta ≤ _; omega)
      have sm := Nat.le_mul_of_pos_left (12*K) pos
      apply (plain _).head
      have e := congrArg mass eq; rw [unary_mass] at e
      unfold base at c1; omega
    let R := base K*p+q
    have ok : ∀ A ∈ List.ofFn a, 4*K ≤ mass A → Fit A (R * load K A) := by
      intro A hx b
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨v,d,e⟩ := f i; obtain ⟨w,u,t⟩ := r i
      have := i.isLt
      rw [if_pos (by omega)] at d
      apply (ih i (all i) e t b).fit.weaken
      exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ d) (by omega))
    obtain ⟨m,b,d,e⟩ := compress_forest K (fun A => R * load K A) (List.ofFn a) ok
    have u := Nat.mul_le_mul_right (12*K) (type_bound h room d)
    apply (write_node (c:=c) e).head
    rw [value_fn,total_mul]
    have v := Nat.mul_le_mul_left R s
    have k : rate K p q = R + base K := by unfold rate R; rw [Nat.mul_succ]; omega
    have y := Nat.le_mul_of_pos_right (base K) l
    rw [k,Nat.add_mul R]
    have eq : base K = K*(12*K)+5 := rfl
    omega
end Tree3.Rose

-- Tree3.Tape
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}

def serial : Tape → Nat
  | [] => 1
  | (i,_)::w => 8*serial w+i

def profile : Tape → Nat → Nat
  | [], _ => 0
  | (_,q)::_, 0 => q
  | _::w, i+1 => profile w i

def Digits (w : Tape) := ∀ x ∈ w, x.1 < 8

theorem Reads.digits {i w} (e : Reads i w) : Digits w := by
  induction e with
  | nil => simp [Digits]
  | top _ ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · dsimp; omega
    exact ih x h
  | chain _ ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · dsimp; omega
    exact ih x h
  | seq _ _ _ _ j k =>
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_refl _
    exact (List.mem_append.mp h).elim (j x) (k x)

theorem serial_pos (w : Tape) : 0 < serial w := by
  induction w with
  | nil => decide
  | cons h l ih => cases h; rw [serial]; omega

theorem serial_lt {w} (e : Digits w) : serial w < 8^(w.length+1) := by
  induction w with
  | nil => decide
  | cons h w ih =>
    cases h with
    | mk x y =>
      rw [serial,List.length_cons,Nat.pow_succ']
      exact pack_lt (ih (fun i a => e _ (List.mem_cons_of_mem _ a))) (e (x,y) (by simp))

theorem prof_cost (w : Tape) (n) : weight (profile w) n ≤ cost w := by
  induction n generalizing w with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases w with
    | nil => rw [weight,profile]; exact ih []
    | cons h w =>
      cases h with
      | mk x y =>
        have eq : ∀ n, weight (profile ((x,y)::w)) (n+1) = weight (profile w) n + y := by
          intro k; induction k with
          | zero => rfl
          | succ k p =>
            rw [weight,p,profile,weight]; omega
        rw [eq]
        have := ih w
        simp [cost] at this ⊢; omega

theorem read_serial {l r : Tape} (a : Digits l) (b : Digits r)
    (eq : serial l = serial r) (len : l.length ≤ K)
    (nums : ∀ i, i < K → profile l i ≤ profile r i) : Follows l r := by
  induction l generalizing r K with
  | nil =>
    cases r with
    | nil => exact Follows.nil
    | cons h w => cases h; rw [serial,serial] at eq; have := serial_pos w; omega
  | cons h w ih =>
    cases h with
    | mk i j =>
      cases r with
      | nil => rw [serial,serial] at eq; have := serial_pos w; omega
      | cons h u =>
        cases h with
        | mk x y =>
          rw [serial,serial] at eq; rw [List.length_cons] at len
          have p : i < 8 := a (i,j) (by simp)
          have q : x < 8 := b (x,y) (by simp)
          obtain ⟨s,rfl⟩ := pack_eq p q eq
          exact Follows.cons (nums 0 (by omega))
            (ih (K:=K-1) (fun _ l => a _ (List.mem_cons_of_mem _ l))
              (fun _ l => b _ (List.mem_cons_of_mem _ l))
              s (by omega) (fun k d => nums (k+1) (by omega)))

def totalSlots (K : Nat) := 32*K^4
def room (K : Nat) := (4*K+1)*K

theorem slots_bound (K : Nat) (k : 1 ≤ K) : rate K (K-1) 2 * K ≤ totalSlots K := by
  unfold rate base totalSlots
  rw [Nat.sub_add_cancel k,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  have x : K*(12*K)*K*K = 12*K^4 := by
    rw [← Nat.mul_assoc K 12 K,Nat.mul_comm K 12, Nat.pow_succ K 3,
        Nat.pow_succ K 2,Nat.pow_two]; simp only [Nat.mul_assoc]
  have l : 5*K*K = 5*K^2 := by rw [Nat.pow_two,Nat.mul_assoc]
  have y := Nat.pow_le_pow_right k (by decide : 2 ≤ 4)
  have z := Nat.le_pow (a:=K) (by decide : 0 < 4)
  omega

theorem room_le (K : Nat) (pos : 0<K) : room K + 3 ≤ totalSlots K := by
  unfold room totalSlots
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,← Nat.pow_two]
  have := Nat.pow_le_pow_right pos (by decide : 2 ≤ 4)
  have := Nat.le_pow (a:=K) (by decide : 0 < 4)
  omega

theorem brief (h : Limited K (room K) U) (p : 0<K) (q : Changes U 2) : Fit U (totalSlots K) := by
  have r : room K = K*(4*K)+K := by
    unfold room; rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (4*K)]
  have a := Nat.le_mul_of_pos_left (4*K) p
  by_cases big : 4*K ≤ mass U
  · have b := h.forks p (by omega)
    have y := h.width p (Nat.le_refl _)
    exact (compact h (by omega) p b q big).fit.weaken
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt y)) (slots_bound K p))
  have m := Nat.le_pow (a:=K) (by decide : 0 < 4)
  exact (plain U).weaken (by unfold totalSlots; omega)
end Tree3.Rose

-- Tree3.RecordProof
set_option exponentiation.threshold 1024
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}

def param (t : Nat) := 12*(t.log2+1)

theorem room_growth (n : Nat) (h : 512 ≤ n) : 2^30*(n+1)^4 ≤ 2^n := by
  induction h with
  | refl => decide
  | @step n h ih =>
    change 512 ≤ n at h
    have r := Nat.pow_le_pow_left (show 8*(n+2) ≤ 9*(n+1) by omega) 4
    rw [Nat.mul_pow,Nat.mul_pow] at r
    have l : (n+2)^4 ≤ 2*(n+1)^4 := by omega
    have u := Nat.mul_le_mul_left (2^30) l
    change 2^30*(n+2)^4 ≤ 2^(n+1)
    rw [Nat.pow_succ 2 n]; omega

theorem space (h : 2^512 ≤ t) : 4*(3*totalSlots (param t))+1 ≤ t := by
  have p : 0<t := Nat.lt_of_lt_of_le (by decide) h
  have b := (Nat.le_log2 (Nat.ne_of_gt p)).mpr h
  have l := Nat.le_trans (room_growth t.log2 b) (Nat.log2_self_le (Nat.ne_of_gt p))
  have s := Nat.pow_pos (n:=4) (show 0<t.log2+1 by omega)
  unfold totalSlots param; rw [Nat.mul_pow]; omega

theorem ample (t) : options t < 2^(param t) := by
  let d := t.log2+1
  have b : t < 2^d := Nat.lt_log2_self
  have l : options t ≤ (2^d)^3 * (2^d)^7 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left b 3) (Nat.pow_le_pow_left (Nat.le_of_lt b) 7)
  rw [← Nat.pow_add,← Nat.pow_mul] at l
  exact Nat.lt_of_le_of_lt l (Nat.pow_lt_pow_of_lt (by decide) (by unfold param d; omega))

theorem dictionary (h : 2^512 ≤ t) {R : Restrictions t} {X : Tree}
    (e : Recordable z t R X) : ∃ w : Tape, Reads (.atomT (choose (parse X))) w ∧
      cost w ≤ X.total ∧ w.length+1 ≤ totalSlots (param t) := by
  obtain ⟨s,_,ok⟩ := choose_scheme R z (Nat.le_trans (by decide : 3 ≤ 2^512) h)
  have a := choose_spec (parse X)
  have u := Scheme.changes (ok _ (allow_down e.1 ((realizes _).into a)))
  have p : 0 < param t := by unfold param; omega
  have l := room_le (param t) p
  have x := space h
  have bound := limited_of_rare a e.2.2 e.2.1 (ample t)
    (show room (param t)+3 ≤ t by omega)
  rw [a.size]
  exact brief bound p u

theorem records : RecordLemma := by
  intro t big R z _
  let P := fun X w => Reads (.atomT (choose (parse X))) w ∧
      cost w ≤ X.total ∧ w.length+1 ≤ totalSlots (param t)
  have pick : ∀ X, ∃ w, Recordable z t R X → P X w := by
    intro X
    by_cases e : Recordable z t R X
    · obtain ⟨w,h⟩ := dictionary big e; exact ⟨w,fun _ => h⟩
    exact ⟨[],fun h => False.elim (e h)⟩
  let W := fun X => choose (pick X)
  let D := 3*totalSlots (param t)
  have good : ∀ X, Recordable z t R X → P X (W X) := fun X => choose_spec (pick X)
  have bd : ∀ X, Recordable z t R X → serial (W X) < 2^D := by
    intro X e
    unfold D; rw [Nat.pow_mul]
    exact Nat.lt_of_lt_of_le (serial_lt (good X e).1.digits)
      (Nat.pow_le_pow_right (by decide) (good X e).2.2)
  refine ⟨D,fun X => (serial (W X)).testBit,fun X => profile (W X),space big,
    fun X h => Nat.le_trans (prof_cost _ _) (good X h).2.1,?_⟩
  intro X Y hx hy bit nums
  have a := good X hx
  have b := good Y hy
  have k := bit_ext (bd X hx) (bd Y hy) bit
  have f := read_serial a.1.digits b.1.digits k
    (show (W X).length ≤ D by unfold D; have := a.2.2; omega) nums
  exact (read_back a.1 b.1 f).back (choose_spec (parse X)) (choose_spec (parse Y))
end Tree3.Rose

-- Tree3.Remaining
namespace Tree3
theorem no_mixed {s N k r} : ¬Mixed s N k r :=
  exclude_mixed Rose.markers Rose.records

theorem odd_given_edits (h : EditLemma) : ParityGoal :=
  parity_from_edits h Rose.markers Rose.records

theorem odd_given_geometry (h : GeometryLemma) : ParityGoal :=
  parity_reduction h Rose.markers Rose.records

theorem odd_if_no_exceptions {s N k r} (a : Longest s N) (top : Top s N k r)
    (clean : ∀ i, ¬r.Exception s k N i) : N = 2*(k+1)-1 ∧ N%2=1 := by
  obtain ⟨max,_⟩ := terminal_formula a top clean
  have e : r.root = r.leaf := Classical.byContradiction (fun ne =>
    no_mixed ⟨a,top.1,top.2.1,clean,ne⟩)
  exact odd_of_largest_monochrome_basic a max top.2.1.1 e
end Tree3

-- Tree3.Rays
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}

def ray (c : Colour) : Nat → T
  | 0 => single c
  | k+1 => unary c (ray c k)
def fan (c d : Colour) (k : Nat) := bud c (fun _ : Fin k => single d)
def basic (r : Shape) (k : Nat) :=
  if r.line then ray r.root k else fan r.root r.leaf k

theorem single_real (c) : Real (single c) (Tree3.one c) := by
  rw [single,Real]
  refine ⟨rfl,Fin.elim0,Fin.elim0,⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,?_⟩,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,
    fun i => Fin.elim0 i⟩
  intro x h b; change x ≤ 0 at b; omega

theorem fan_real (c d k) :
    Real (fan c d k) ((Shape.mk false c d (by simp)).tree k) := by
  rw [fan,Real]
  refine ⟨rfl,fun _ => Tree3.one d,fun i _ => i.val+1,
    ⟨⟨fun _ _ _ => Nat.succ_pos _,fun i _ _ => i.isLt,?_,?_⟩,?_,?_,?_⟩,
    fun _ => single_real d⟩
  · intro i j x y a b e
    change x ≤ 0 at a; change y ≤ 0 at b
    exact ⟨Fin.ext (by omega),by omega⟩
  · intro x h b; change x ≤ k at b
    exact ⟨⟨x-1,by omega⟩,0,Nat.zero_le _,by dsimp; omega⟩
  · intro i x h; change x ≤ 0 at h; have : x=0 := by omega
    subst x; rfl
  · intro i j x _ _; simp [Shape.tree,Shape.joint]
  · intro i j _ _ _ _ h
    simp [Shape.tree,Shape.joint,show i.val ≠ j.val from fun e => h (Fin.ext e)]

theorem ray_real (c k) :
    Real (ray c k) ((Shape.mk true c c (fun _ => rfl)).tree k) := by
  let r := Shape.mk true c c (fun _ => rfl)
  induction k with
  | zero => exact single_real c
  | succ k ih =>
    rw [ray,unary,Real]
    refine ⟨rfl,fun _ => r.tree k,fun _ x => x+1,
      ⟨⟨fun _ _ _ => Nat.succ_pos _,fun _ _ h => Nat.succ_le_succ h,?_,?_⟩,
        ?_,?_,?_⟩,fun _ => ih⟩
    · intro i j x y a b e; exact ⟨Fin.ext (by omega),by omega⟩
    · intro x a b; change x ≤ k+1 at b
      exact ⟨0,x-1,show x-1 ≤ k by omega,by omega⟩
    · intro _ x _; simp [r,Shape.tree,Shape.colour]
    · intro _ x y _ _; change min (x+1) (y+1) = min x y + 1; omega
    · intro i j _ _ _ _ ne; exact False.elim (ne (Fin.ext (by omega)))

theorem basic_real (r k) : Real (basic r k) (r.tree k) := by
  cases r with
  | mk l c d u =>
    cases l
    · exact fan_real c d k
    · have := u rfl; subst d; exact ray_real c k

@[simp] theorem basic_mass (r k) : mass (basic r k) = k+1 := (basic_real r k).size.symm
@[simp] theorem ray_mass (c k) : mass (ray c k) = k+1 := (ray_real c k).size.symm
@[simp] theorem fan_mass (c d k) : mass (fan c d k) = k+1 := (fan_real c d k).size.symm

theorem basic_mono (r) {i j} (b : i ≤ j) : basic r i ⊑ₜ basic r j :=
  (basic_real _ _).sub (basic_real _ _) (r.mono b)

theorem ray_mono (c) {i j} (b : i ≤ j) : ray c i ⊑ₜ ray c j :=
  (ray_real _ _).sub (ray_real _ _) (Shape.mono _ b)

theorem ray_at (v : ray d (k+1) ⊑ₜ bud c a) :
    ∃ i, ray d (k+1-(if c=d then 1 else 0)) ⊑ₜ a i := by
  rw [ray,unary] at v
  rcases casesSub v with ⟨j,g⟩|⟨e,f,_,q⟩
  · refine ⟨j, (ray_mono _ (Nat.sub_le _ _)).trans ?_⟩
    rw [ray]; exact g
  · refine ⟨f 0,?_⟩; rw [if_pos e.symm]; exact q 0

theorem ray_up {i : Fin n} (v : ray d (k+1-(if c=d then 1 else 0)) ⊑ₜ a i) :
    ray d (k+1) ⊑ₜ bud c a := by
  split at v
  · rename_i e; subst c; rw [ray,unary]
    exact link rfl ⟨fun _ => i,fun x y _ => Fin.ext (by omega),fun _ => v⟩
  exact v.trans (child _ _ _)

theorem fan_at (v : fan d z k ⊑ₜ bud c a) :
    (∃ i, fan d z k ⊑ₜ a i) ∨ (d=c ∧ Pairs Sub (fun _ : Fin k => single z) a) :=
  casesSub v

theorem shape_id {r q : Shape} (u : 2 ≤ k) (e : r.tree k ≼ q.tree s) : r = q := by
  have fit := (q.classify e).resolve_right (fun t => by have : k=0 := t.2.1; omega)
  have a : r.root = q.root := fit.1 0 (Nat.zero_le _)
  have b : r.leaf = q.leaf := fit.1 1 (by rw [Shape.size]; omega)
  have g : r.joint 1 2 = q.joint 1 2 := fit.2 1 2 (by rw [Shape.size]; omega) u
  have l : r.line=q.line := by
    unfold Shape.joint at g
    cases x : r.line <;> cases y : q.line <;> simp_all only [Bool.false_eq_true,if_false,if_true]
    all_goals contradiction
  cases r; cases q; congr
end Tree3.Rose

-- Tree3.Grove
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}
variable {l p q : Forest}

def grove (c : Colour) (l : Forest) := bud c l.get

theorem as_list (l : Forest) : List.ofFn l.get = l := by
  apply List.ext_getElem List.length_ofFn
  intro i _ _; rw [List.getElem_ofFn]; rfl

theorem as_bud (c : Colour) (a : Fin n → T) : grove c (List.ofFn a) = bud c a := by
  let k := List.ofFn a
  have len : k.length=n := List.length_ofFn
  suffices g : ∀ (l : Forest) (h : l.length=n),
      (∀ i : Fin n, l.get ⟨i.val,by omega⟩ = a i) → grove c l = bud c a by
    exact g k len (by intro i; unfold k; simp only [List.get_eq_getElem,List.getElem_ofFn])
  clear len k; intro l h; subst n; intro e; exact congrArg (bud c) (funext e)

theorem grove_mass (c l) : mass (grove c l) = value mass l + 1 := by
  rw [grove,mass,← value_fn,as_list]

theorem under (c : Colour) (h : U ∈ l) : U ⊑ₜ grove c l := by
  obtain ⟨j,rfl⟩ := List.get_of_mem h
  exact child _ _ _

theorem move (c : Colour) (h : l.Perm p) : Iso (grove c l) (grove c p) :=
  ⟨link rfl (Mat.perm h),link rfl (Mat.perm h.symm)⟩

theorem move_out (c : Colour) {i : Fin n} :
    ∃ l, Iso (bud c a) (grove c (a i::l)) ∧ (List.ofFn a).Perm (a i::l) := by
  have p := List.perm_cons_erase (l:=List.ofFn a) (a:=a i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have e := move c p
  rw [as_bud] at e; exact ⟨_,e,p⟩

theorem side_small (h : U ∈ l) : mass U ≤ value mass l := by
  have e := (under 0 h).size
  rw [grove_mass] at e
  obtain ⟨j,rfl⟩ := List.get_of_mem h
  have a := smaller 0 l.get j
  change _ < mass (grove 0 l) at a
  rw [grove_mass] at a; omega

theorem count_step (P) (n) : count (n+1) P =
    (if P 0 then 1 else 0) + count n (fun i => P (i+1)) := by
  unfold count indices; rw [List.range_succ_eq_map,List.filter_cons,List.filter_map]
  by_cases a : P 0 <;> simp [a,Function.comp_def,Nat.add_comm]

noncomputable def bit (z : Colour) (U : T) := if single z ⊑ₜ U then 1 else 0
noncomputable def hits (z : Colour) (l : Forest) := value (bit z) l

theorem value_count (z : Colour) (l : Forest) :
    hits z l = count l.length (fun i => ∃ h : i<l.length, single z ⊑ₜ l.get ⟨i,h⟩) := by
  induction l with
  | nil => simp [count,indices,hits]
  | cons U l ih =>
    rw [hits,value_cons]; change bit z U + hits z l = _
    rw [ih]; erw [count_step _ l.length]
    congr 1
    · simp [bit]
    · apply congrArg (count l.length)
      funext i; apply propext
      exact ⟨fun ⟨hi,b⟩ => ⟨Nat.succ_lt_succ hi,b⟩,
        fun ⟨hi,b⟩ => ⟨Nat.lt_of_succ_lt_succ hi,b⟩⟩

theorem fan_link : Pairs Sub (fun _ : Fin k => single z) l.get ↔ k ≤ hits z l := by
  rw [value_count]
  let P := fun i => ∃ h : i < l.length, single z ⊑ₜ l.get ⟨i,h⟩
  constructor
  · rintro ⟨f,u,g⟩
    let d := fun i => if h : i<k then (f ⟨i,h⟩).val else 0
    apply count_in d
    · intro i b; unfold d; rw [dif_pos b]; exact ⟨(f _).isLt,(f _).isLt,g ⟨i,b⟩⟩
    · intro i j x y e; unfold d at e; rw [dif_pos x,dif_pos y] at e
      exact congrArg Fin.val (u _ _ (Fin.ext e))
  intro v
  have spec : ∀ i : Fin k, atIdx l.length P i.val < l.length ∧ P (atIdx l.length P i.val) :=
    fun i => idx_spec (Nat.lt_of_lt_of_le i.isLt v)
  refine ⟨fun i => ⟨_,(spec i).1⟩,?_,?_⟩
  · intro i j e
    have eq := congrArg Fin.val e
    exact Fin.ext (idx_inj (n:=l.length) (P:=P)
      (Nat.lt_of_lt_of_le i.isLt v) (Nat.lt_of_lt_of_le j.isLt v) eq)
  · intro i; obtain ⟨_,e⟩ := (spec i).2; exact e

theorem fan_iff : fan d z k ⊑ₜ grove c l ↔
    (∃ A ∈ l, fan d z k ⊑ₜ A) ∨ (d=c ∧ k ≤ hits z l) := by
  constructor
  · intro e; rcases fan_at e with ⟨i,h⟩|⟨u,r⟩
    · exact Or.inl ⟨_,List.get_mem _ _,h⟩
    · exact Or.inr ⟨u,fan_link.mp r⟩
  · rintro (⟨A,v,e⟩|⟨rfl,e⟩)
    · exact e.trans (under _ v)
    · exact link rfl (fan_link.mpr e)

theorem ray_iff : ray d (k+1) ⊑ₜ grove c l ↔
    ∃ A ∈ l, ray d (k+1-(if c=d then 1 else 0)) ⊑ₜ A := by
  constructor
  · intro e; obtain ⟨i,h⟩ := ray_at e; exact ⟨_,List.get_mem _ _,h⟩
  · rintro ⟨A,v,h⟩; obtain ⟨j,rfl⟩ := List.get_of_mem v; exact ray_up h
end Tree3.Rose

-- Tree3.Trim
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}
variable {l p q : Forest}

theorem bit_le (z U) : bit z U ≤ 1 := by unfold bit; split <;> omega
theorem hits_length (z l) : hits z l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons U l ih =>
    rw [hits,value_cons,List.length_cons]; unfold hits at ih; have := bit_le z U; omega

theorem iso_grove (c) (e : U ⊑ₜ V) (l) : grove c (U::l) ⊑ₜ grove c (V::l) :=
  link rfl (Mat.push e (Mat.refl _))

theorem choose_leaf (h : value mass l < 2*hits z l) :
    ∃ U ∈ l, mass U = 1 ∧ single z ⊑ₜ U := by
  induction l with
  | nil => simp [hits] at h
  | cons U l ih =>
    rw [hits,value_cons,value_cons] at h
    have p := positive U
    by_cases d : mass U < 2*bit z U
    · unfold bit at d; split at d
      · exact ⟨U,by simp,by omega,by assumption⟩
      · omega
    obtain ⟨A,v,e,b⟩ := ih (by unfold hits; omega)
    exact ⟨_,List.mem_cons_of_mem U v,e,b⟩

def MaxR (r : Shape) (s : Nat) (U : T) :=
  basic r s ⊑ₜ U ∧ ¬basic r (s+1) ⊑ₜ U

def Trim (f : Nat → T) (s : Nat) (U : T) :=
  ∃ V, V ⊑ₜ U ∧ mass V + 1 = mass U ∧ f (s-1) ⊑ₜ V ∧ ¬f s ⊑ₜ V

theorem top_trim (_x : fan c z s ⊑ₜ grove c l) (no : ¬fan c z (s+1) ⊑ₜ grove c l)
    (matchs : s ≤ hits z l) (near : value mass l + 1 < 2*s) :
    Trim (fan c z) s (grove c l) := by
  have eq : s = hits z l := by
    have ns : ¬ s+1 ≤ hits z l := fun a => no (fan_iff.mpr (Or.inr ⟨rfl,a⟩))
    omega
  obtain ⟨A,b,u,v⟩ := choose_leaf (l:=l) (z:=z) (by omega)
  obtain ⟨d,g,rfl⟩ := List.append_of_mem b
  have p : (d++A::g).Perm (A::(d++g)) := List.perm_middle
  have m := value_perm mass p; rw [value_cons,u] at m
  have h := value_perm (bit z) p
  rw [value_cons,bit,if_pos v] at h
  unfold hits at eq
  have n : hits z (d++g) = s-1 := by unfold hits; omega
  refine ⟨grove c (d++g),(show grove c (d++g) ⊑ₜ grove c (A::(d++g)) from
    link rfl (Mat.skip _ (Mat.refl _))).trans (move c p).2,
    by rw [grove_mass,grove_mass]; omega,fan_iff.mpr (Or.inr ⟨rfl,Nat.le_of_eq n.symm⟩),?_⟩
  intro e
  rcases fan_iff.mp e with ⟨B,w,a⟩|⟨_,u⟩
  · have b := a.size; rw [fan_mass] at b
    obtain ⟨j,f,r⟩ := List.append_of_mem w
    have t : (d++g).Perm (B::(j++f)) := by rw [r]; exact List.perm_middle
    have h1 := value_perm mass t
    have h2 := value_perm (bit z) t
    rw [value_cons] at h1; rw [value_cons] at h2
    have u1 := Nat.le_trans (hits_length z (j++f)) (count_cost _)
    unfold hits at u1
    have := bit_le z B
    omega
  · omega

theorem trim_fan (h : fan d z s ⊑ₜ U) (no : ¬fan d z (s+1) ⊑ₜ U)
    (near : mass U < 2*s) : Trim (fan d z) s U := by
  induction U with
  | @bud c n a ih =>
    rcases fan_at h with ⟨i,e⟩|⟨rfl,w⟩
    · have ns : ¬ fan d z (s+1) ⊑ₜ a i := fun g => no (g.trans (child _ _ i))
      obtain ⟨V,u,size,lo,hi⟩ := ih i e ns (Nat.lt_trans (smaller _ _ _) near)
      obtain ⟨l,p,_⟩ := move_out c (a:=a) (i:=i)
      have t := p.size; rw [grove_mass,value_cons] at t
      have b := e.size; rw [fan_mass] at b
      refine ⟨grove c (V::l),(iso_grove c u l).trans p.2,
        by rw [grove_mass,value_cons]; omega,lo.trans (under _ (by simp)),?_⟩
      intro k
      rcases fan_iff.mp k with ⟨A,v,q⟩|⟨_,k⟩
      · rcases List.mem_cons.mp v with rfl|w
        · exact hi q
        have := side_small w; have g := q.size; rw [fan_mass] at g; omega
      · have y := hits_length z (V::l); rw [List.length_cons] at y
        have := count_cost l; omega
    · rw [← as_bud d a] at h no near ⊢
      apply top_trim h no _ (by rwa [grove_mass] at near)
      apply fan_link.mp
      have eq : Pairs Sub a (List.ofFn a).get := by
        refine ⟨fun i => ⟨i.val,by simp⟩,fun i j e => ?_,?_⟩
        · have u := congrArg Fin.val e; exact Fin.ext u
        · intro i; simp only [List.get_eq_getElem,List.getElem_ofFn]; exact Sub.refl _
      exact w.trans eq

theorem trim_ray (h : ray d s ⊑ₜ U) (no : ¬ray d (s+1) ⊑ₜ U)
    (near : mass U + 2 < 2*s) : Trim (ray d) s U := by
  induction U generalizing s with
  | @bud c n a ih =>
    cases s with
    | zero => omega
    | succ k =>
      let j := k+1-(if c=d then 1 else 0)
      obtain ⟨i,e⟩ := ray_at h
      change ray d j ⊑ₜ a i at e
      have b := e.size; rw [ray_mass] at b
      have l : j+1 = k+1+1-(if c=d then 1 else 0) := by unfold j; split <;> omega
      have miss : ¬ray d (j+1) ⊑ₜ a i := by
        intro t; apply no; apply ray_up (i:=i); rwa [← l]
      obtain ⟨f,p,_⟩ := move_out c (a:=a) (i:=i)
      have u := p.size; rw [grove_mass,value_cons] at u
      have lower : k ≤ j := by unfold j; split <;> omega
      by_cases easy : c=d ∧ value mass f = 0
      · have tj : j=k := by unfold j; rw [if_pos easy.1]; omega
        rw [tj] at e miss
        exact ⟨a i,child _ _ i,by omega,e,miss⟩
      have bound : mass (a i) + 2 < 2*j := by
        by_cases g : c=d
        · have ne : value mass f ≠ 0 := fun e => easy ⟨g,e⟩
          unfold j; rw [if_pos g]; omega
        unfold j; rw [if_neg g]; omega
      obtain ⟨V,t,size,lo,hi⟩ := ih i e miss bound
      refine ⟨grove c (V::f),(iso_grove c t f).trans p.2,
        by rw [grove_mass,value_cons]; omega,?_,?_⟩
      · change ray d k ⊑ₜ _
        cases k with
        | zero => have := positive (bud c a); omega
        | succ k =>
          apply ray_iff.mpr; refine ⟨V,by simp,?_⟩
          rwa [show k+1-(if c=d then 1 else 0) = j-1 by unfold j; split <;> omega]
      intro o
      obtain ⟨A,v,w⟩ := ray_iff.mp o
      change ray d j ⊑ₜ A at w
      rcases List.mem_cons.mp v with rfl|v
      · exact hi w
      have r := w.size; rw [ray_mass] at r; have := side_small v; omega

theorem trim_basic (h : MaxR r s U) (near : mass U + 2 < 2*s) :
    Trim (basic r) s U := by
  unfold MaxR basic at h
  unfold Trim basic
  cases e : r.line
  · simp only [e,Bool.false_eq_true,if_false] at h ⊢
    exact trim_fan h.1 h.2 (by omega)
  · simp only [e,if_true] at h ⊢
    exact trim_ray h.1 h.2 near

theorem shorten (h : MaxR r s U) (j : Nat) (near : mass U + j + 2 < 2*s) :
    ∃ V, V ⊑ₜ U ∧ mass V + j = mass U ∧ MaxR r (s-j) V := by
  induction j with
  | zero => exact ⟨U,Sub.refl _,rfl,h⟩
  | succ j ih =>
    obtain ⟨V,v,b,q⟩ := ih (by omega)
    obtain ⟨W,e,m,y,z⟩ := trim_basic q (by omega)
    exact ⟨W,e.trans v,by omega,y,by rwa [show s-(j+1)+1=s-j by omega]⟩

theorem MaxR.not_basic (h : MaxR r s U) (pos : 2 ≤ s) (extra : s+1 < mass U)
    (q : Shape) (k) : ¬ tree U ≼ q.tree k := by
  intro a
  have e := shape_id pos ((h.1.back (basic_real _ _) (realizes _)).trans a)
  subst q
  have z := (realizes U).size
  have l : s < (tree U).n := by unfold Tree.total at z; omega
  have b := (r.alternative (Nat.lt_of_lt_of_le (by decide) pos) a).resolve_left
    (fun x => Nat.not_le_of_gt l x.size)
  exact h.2 ((basic_real _ _).sub (realizes _) b)

theorem MaxR.unique (x : MaxR r s U) (y : MaxR r k V) (p : Iso U V) : s=k := by
  by_cases e : s<k
  · exact False.elim (x.2 (((basic_mono r e).trans y.1).trans p.2))
  by_cases f : k<s
  · exact False.elim (y.2 (((basic_mono r f).trans x.1).trans p.1))
  omega

end Tree3.Rose

-- Tree3.GrowthBank
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}

theorem between {Y : Tree} (emb : Y ≼ X) (h : Y.n < k) (b : k ≤ X.n) :
    ∃ Z : Tree, Y ≼ Z ∧ Z ≼ X ∧ Z.n=k := by
  obtain ⟨f,d,i,a,w⟩ := emb
  have map : Map Y X f := ⟨d,i,a,w⟩
  let P := fun x => Hit Y f x ∨ x=0
  have bd : ∀ x, P x → x ≤ X.n := by
    rintro x (⟨j,l,rfl⟩|rfl)
    · exact d j l
    · omega
  have c : Closed X P := by
    refine ⟨Or.inr rfl,bd,?_⟩
    intro x y l u
    have bx := bd _ l; have by' := bd _ u
    rcases l with ⟨j,q,rfl⟩|rfl
    · rcases u with ⟨k,v,rfl⟩|rfl
      · rw [w _ _ q v]; exact Or.inl ⟨_,Y.bound q v,rfl⟩
      rw [X.comm _ _ bx by',X.root _ bx]; exact Or.inr rfl
    · rw [X.root _ by']; exact Or.inr rfl
  have le : card X P ≤ card X (Hit Y f) + count X.total (fun x => x=0) :=
    count_union (fun _ _ r => r)
  rw [map.range_count] at le
  have := count_one (n:=X.total) (x:=0)
  obtain ⟨Q,u,p,l⟩ := closed_grow c (m:=k+1)
    (by unfold Tree.total at le this; omega) (Nat.succ_le_succ b)
  obtain ⟨Z,t,e,g,_,gb,gi,gc,gm⟩ := induce u l
  have hf : ∀ j, j ≤ Y.n → Q (f j) := fun j h => p _ (Or.inl ⟨j,h,rfl⟩)
  refine ⟨Z,⟨fun j => g (f j),fun j v => by rw [t]; exact gb _ (hf _ v),
    fun x y l r q => i x y l r (gi _ _ (hf _ l) (hf _ r) q),?_,?_⟩,e,t⟩
  · intro x b; rw [gc _ (hf _ b),a _ b]
  · intro x y b c; rw [gm _ _ (hf _ b) (hf _ c),w _ _ b c]

structure Bank (X : Tree) (w k : Nat) where
  F : Nat → Tree
  ok : ∀ j, j < w*w → F j ≼ X ∧ (F j).n ≤ k ∧ g X - w ≤ g (F j) ∧
    ∀ r : Shape, ¬ F j ≼ r.tree k
  inj : ∀ j m, j < w*w → m < w*w → Same (F j) (F m) → j=m

theorem bank {w : Nat} (pos : 0<w) (above : k < X.n) (space : g X + 2*w ≤ k)
    (room : 4*w+3 ≤ g X) : Nonempty (Bank X w k) := by
  obtain ⟨r,x⟩ := realize X
  let s := g X
  have pick : ∀ j : Nat, ∃ U : T, j < w*w →
      tree U ≼ X ∧ mass U+j%w=s+1+w+j/w ∧ MaxR r (s-j%w) U := by
    intro j
    by_cases d : j < w*w
    · have div := (Nat.div_lt_iff_lt_mul pos).mpr d
      have mod := Nat.mod_lt j pos
      have non := Nat.zero_le (j/w)
      obtain ⟨Z,l,t,b⟩ := between x (k:=s+w+j/w)
        (by rw [Shape.size]; omega) (by unfold s; omega)
      obtain ⟨V,y⟩ := parse Z
      have m : MaxR r s V := ⟨(basic_real _ _).sub y l,fun e => by
        have a : BasicAt X (s+1) := ⟨r,(e.back (basic_real _ _) y).trans t⟩
        have := a.le; unfold s at *; omega⟩
      have v := y.size; unfold Tree.total at v
      have s0 : 4*w+3 ≤ s := room
      obtain ⟨U,q,u,r⟩ := shorten m (j%w) (by omega)
      exact ⟨U,fun _ => ⟨(q.back (realizes _) y).trans t,by omega,r⟩⟩
    exact ⟨single 0,fun u => False.elim (d u)⟩
  let F := fun i => choose (pick i)
  have sp : ∀ j, j < w*w →
      tree (F j) ≼ X ∧ mass (F j)+j%w=s+1+w+j/w ∧ MaxR r (s-j%w) (F j) :=
    fun i => choose_spec (pick i)
  have sz : s+2*w ≤ k := space
  have low : 4*w+3 ≤ s := room
  refine ⟨⟨fun j => tree (F j),?_,?_⟩⟩
  · intro j h
    obtain ⟨v,b,m⟩ := sp _ h
    have div := (Nat.div_lt_iff_lt_mul pos).mpr h
    have mod := Nat.mod_lt j pos
    have non := Nat.zero_le (j/w)
    have a := (realizes (F j)).size; unfold Tree.total at a
    have l : BasicAt (tree (F j)) (s-j%w) := ⟨r,m.1.back (basic_real _ _) (realizes _)⟩
    exact ⟨v,by dsimp only; omega,Nat.le_trans (show s-w ≤ s-j%w by omega) l.le,
      fun q => m.not_basic (by omega) (by omega) q k⟩
  · intro i j a b y
    have e : Iso (F i) (F j) := ⟨y.1,y.2⟩
    obtain ⟨_,u,p⟩ := sp _ a; obtain ⟨_,v,q⟩ := sp _ b
    have m := p.unique q e; have := e.size
    have := Nat.mod_lt i pos; have := Nat.mod_lt j pos
    have d : i/w = j/w := by omega
    have r : i%w = j%w := by omega
    exact (Nat.div_add_mod i w).symm.trans (by rw [d,r,Nat.div_add_mod])
end Tree3.Rose

-- Tree3.Clip
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}
variable {l p q : Forest}

def Clip (m : Nat) (U V : T) :=
  ∀ A, mass A ≤ m → A ⊑ₜ U → A ⊑ₜ V
theorem Sub.clip (h : U ⊑ₜ V) : Clip m U V := fun _ _ e => e.trans h
theorem Clip.lower (e : Clip m U V) (l : n ≤ m) : Clip n U V :=
  fun _ h => e _ (Nat.le_trans h l)
theorem Clip.after (e : Clip m U V) (l : V ⊑ₜ W) : Clip m U W :=
  fun _ h a => (e _ h a).trans l

theorem clip_node {b : Fin n → T} (g : ∀ i, Clip m (a i) (b i)) :
    Clip m (bud c a) (bud c b) := by
  intro A size e
  cases A with
  | bud d v =>
    rcases casesSub e with ⟨j,r⟩|⟨eq,f,inj,u⟩
    · exact (g j _ size r).trans (child _ _ _)
    · exact link eq ⟨f,inj,fun i => g _ _ (Nat.le_trans
        (Nat.le_of_lt (smaller d v i)) size) (u i)⟩

@[simp] theorem run_mass (c n U) : mass (run c n U) = mass U + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,unary_mass,ih,Nat.add_assoc]

theorem run_down (c n U) : U ⊑ₜ run c n U := run_sub (n:=0) (Sub.refl _) (Nat.zero_le _)

theorem clip_run (h : Clip m U V) (le : m ≤ n) (c k) :
    Clip m (run c k U) (run c n V) := by
  intro A size e
  suffices ∀ B, B ⊑ₜ run c k U → mass B ≤ m → ∀ l, mass B ≤ l → B ⊑ₜ run c l V from
    this _ e size n (Nat.le_trans size le)
  clear e size A
  induction k with
  | zero => exact fun B r s l _ => (h B s r).trans (run_down _ _ _)
  | succ k ih =>
    intro B r s l q
    cases l with
    | zero => have := positive B; omega
    | succ l =>
      cases B with
      | bud d f =>
        rw [run,unary] at r
        rcases casesSub r with ⟨_,u⟩|⟨eq,g,inj,v⟩
        · exact ih _ u s _ q
        rw [run,unary]
        exact link eq ⟨g,inj,fun i => ih _ (v i)
          (Nat.le_trans (Nat.le_of_lt (smaller d f i)) s) l
          (by have := smaller d f i; omega)⟩

theorem basic_clip (r : Shape) (k m) : Clip m (basic r k) (basic r m) := by
  intro A size h
  have v := h.back (realizes _) (basic_real _ _)
  have x := (realizes A).size
  unfold Tree.total at x
  exact (realizes _).sub (basic_real _ _) (r.shrink (by omega) v (by omega))

def Lex3 (x y w X Y W : Nat) :=
  x < X ∨ x=X ∧ (y < Y ∨ y=Y ∧ w ≤ W)

theorem block (h : Thin m X) (F : Nat → Nat → Nat → T)
    (size : ∀ x y w, mass (F x y w) ≤ 3*x+2*y+w+21)
    (order : ∀ x y w p q r, F x y w ⊑ₜ F p q r → Lex3 x y w p q r)
    (fit : ∀ x y w, Clip m (F x y w) U) (e : tree U ≼ X) : False := by
  let G : Triple := {
    F := fun x y w => tree (F x y w)
    size := by
      intro x y w; have b := (realizes (F x y w)).size
      have := size x y w; unfold Tree.total at b
      change (tree (F x y w)).n ≤ _; omega
    order := order }
  obtain ⟨x,y,w,Y,b,v,no⟩ := h G
  obtain ⟨A,a⟩ := parse Y
  exact no (((fit x y w A (by rw [← a.size]; exact b)
    (a.sub (realizes _) v)).back a (realizes _)).trans e)
end Tree3.Rose

-- Tree3.Spikes
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}
variable {l p q : Forest}

abbrev spike (c d : Colour) (U : T) := tooth c d true U
theorem spike_mass (c d U) : mass (spike c d U) = mass U + 2 := by
  unfold spike tooth; rw [if_pos rfl,mass,total,total,total]
  change mass U + (mass (single d)+0)+1 = _
  rw [single_mass]

theorem spike_down (c d U) : U ⊑ₜ spike c d U :=
  child c (fun i : Fin 2 => if i.val=0 then U else single d) 0

theorem spike_clip (h : Clip m U V) : Clip m (spike c d U) (spike c d V) := by
  unfold spike tooth; rw [if_pos rfl,if_pos rfl]
  apply clip_node; intro i; dsimp only; split
  · exact h
  · exact (Sub.refl _).clip

theorem unary_peel (h : unary c U ⊑ₜ unary d V) : U ⊑ₜ V := by
  rcases casesSub h with ⟨i,q⟩|⟨_,_,_,u⟩
  · exact (child c (fun _ : Fin 1 => U) 0).trans q
  exact u 0

theorem spike_pass (h : spike c d U ⊑ₜ run z k V) : spike c d U ⊑ₜ V := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases casesSub h with ⟨_,v⟩|⟨_,p⟩
    · exact ih v
    have := p.le; omega

theorem no_spike_ray (c d U z k) : ¬ spike c d U ⊑ₜ ray z k := by
  intro h
  induction k with
  | zero => have a := h.size; rw [spike_mass,ray_mass] at a; omega
  | succ k ih =>
    rcases casesSub h with ⟨_,v⟩|⟨_,p⟩
    · exact ih v
    have := p.le; omega

theorem spike_peel {x y} (v : spike c d U ⊑ₜ spike x y V) (u : 1 < mass U) :
    U ⊑ₜ V := by
  rcases casesSub v with ⟨i,h⟩|⟨_,f,_,q⟩
  · have l := (spike_down c d U).trans h
    change U ⊑ₜ (if i.val=0 then V else single y) at l
    split at l
    · exact l
    have t := l.size; rw [single_mass] at t; omega
  · have l := q 0
    change U ⊑ₜ (if (f 0).val=0 then V else single y) at l
    split at l
    · exact l
    have t := l.size; rw [single_mass] at t; omega

theorem stem_count {x y} (e : run c n (spike c d U) ⊑ₜ run x m (spike x y V))
    (stop : ¬ spike c d U ⊑ₜ V) : n ≤ m := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have l : spike c d U ⊑ₜ V ∨ spike c d U ⊑ₜ single y := by
        rcases casesSub e with ⟨i,h⟩|⟨_,f,_,q⟩
        · have v := (run_down c (n+1) (spike c d U)).trans h
          change spike c d U ⊑ₜ (if i.val=0 then V else single y) at v; split at v <;> first | exact Or.inl v | exact Or.inr v
        · have v := (run_down c n (spike c d U)).trans (q 0)
          change spike c d U ⊑ₜ (if (f 0).val=0 then V else single y) at v
          split at v <;> first | exact Or.inl v | exact Or.inr v
      have t := (l.resolve_left stop).size
      rw [single_mass,spike_mass] at t; omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => exact Nat.succ_le_succ (ih (unary_peel e))

def spine3 (c d : Colour) (x y w : Nat) :=
  run c x (spike c d (run c y (spike c d (ray c (w+1)))))

theorem spine3_order (c d x y w a b j) (e : spine3 c d x y w ⊑ₜ spine3 c d a b j) :
    Lex3 x y w a b j := by
  unfold spine3 at e
  have stop : ¬spike c d (run c y (spike c d (ray c (w+1)))) ⊑ₜ
      run c b (spike c d (ray c (j+1))) := by
    intro h
    have u := spike_peel (spike_pass h) (by rw [run_mass,spike_mass]; omega)
    exact no_spike_ray _ _ _ _ _ ((run_down _ _ _).trans u)
  have p := stem_count e stop
  have f := spike_peel (spike_pass ((run_down _ _ _).trans e)) (by rw [run_mass,spike_mass]; omega)
  have q := stem_count f (no_spike_ray _ _ _ _ _)
  have g := spike_peel (spike_pass ((run_down _ _ _).trans f)) (by rw [ray_mass]; omega)
  have u := g.size; rw [ray_mass,ray_mass] at u
  unfold Lex3; omega

def teeth (c d : Colour) : Nat → T → T
  | 0, U => U
  | k+1, U => spike c d (teeth c d k U)

theorem teeth_add (c d x y U) :
    teeth c d (x+y) U = teeth c d y (teeth c d x U) := by
  induction y with
  | zero => rfl
  | succ y ih => rw [← Nat.add_assoc,teeth,teeth.eq_2 c d _ y,ih]

theorem teeth_run (c d n U) : run c n U ⊑ₜ teeth c d n U := by
  induction n with
  | zero => exact Sub.refl _
  | succ n ih =>
    exact link rfl ⟨fun _ => 0,fun i j _ => Fin.ext (by omega),fun _ => ih⟩

theorem teeth_ray (c d m U) : ray c m ⊑ₜ teeth c d (m+1) U := by
  induction m with
  | zero => exact at_root (spike c d U)
  | succ m ih =>
    exact link rfl ⟨fun _ => 0,fun i j _ => Fin.ext (by omega),fun _ => ih⟩

theorem thin_teeth (h : Thin m X) (c d U) :
    ¬ tree (teeth c d (3*m+3) U) ≼ X := by
  intro e
  apply block h (spine3 c d) _ (spine3_order c d) _ e
  · intro x y w; unfold spine3; rw [run_mass,spike_mass,run_mass,spike_mass,ray_mass]; omega
  intro x y w
  unfold spine3
  rw [show 3*m+3 = ((m+1+1)+m+1)+m by omega,teeth_add,teeth.eq_2 c d U (m+1+1+m)]
  apply Clip.after _ (teeth_run _ _ _ _)
  apply clip_run _ (Nat.le_refl _)
  apply spike_clip
  rw [teeth_add]
  apply Clip.after _ (teeth_run _ _ _ _)
  apply clip_run _ (Nat.le_refl _)
  rw [teeth.eq_2 c d U (m+1)]
  apply spike_clip
  have r := basic_clip (Shape.mk true c c (fun _ => rfl)) (w+1) m
  exact r.after (teeth_ray _ _ _ _)
end Tree3.Rose

-- Tree3.ThinFork
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}
variable {l p q : Forest}

def dye (c d : Colour) := 3*c.val+d.val
theorem dye_inj {x y} (h : dye c d = dye x y) : c=x ∧ d=y := by
  unfold dye at h; exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
theorem dye_lt (c d) : dye c d < 9 := by unfold dye; omega

def dec (f : Nat → Nat) (i j : Nat) := if j=i then f j-1 else f j
theorem dec_weight (f : Nat → Nat) {i} (h : 0<f i) (n) :
    weight (dec f i) n + (if i<n then 1 else 0) = weight f n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight,weight,dec]
    by_cases e : n=i
    · subst n; simp at ih ⊢; omega
    rw [if_neg e]; split at ih <;> split <;> omega

theorem from_caps (U : T) (f : Nat → Nat)
    (cap : ∀ c d V, ¬ teeth c d (f (dye c d)+1) V ⊑ₜ U) : Budget U (weight f 9) := by
  induction U generalizing f with
  | @bud c n a ih =>
    rw [Budget]; intro i
    by_cases hi : 2 ≤ n
    · obtain ⟨j,ne⟩ : ∃ j : Fin n, i ≠ j := by
        by_cases e : i.val=0
        · exact ⟨⟨1,by omega⟩,by intro q; have := congrArg Fin.val q; simp at this; omega⟩
        exact ⟨⟨0,by omega⟩,fun q => e (congrArg Fin.val q)⟩
      let d := root (a j)
      have no : ∀ V, ¬ teeth c d (f (dye c d)) V ⊑ₜ a i :=
        fun V e => cap c d V (tooth_sub e ne true)
      have p : 0 < f (dye c d) := by
        apply Nat.pos_of_ne_zero; intro t
        have h := no (a i); rw [t,teeth] at h; exact h (Sub.refl _)
      refine ⟨weight (dec f (dye c d)) 9,?_,ih i _ ?_⟩
      · rw [if_pos hi]
        have e := dec_weight f p 9; rw [if_pos (dye_lt _ _)] at e; omega
      intro x y V h
      rw [dec] at h; split at h
      · rename_i g; obtain ⟨rfl,rfl⟩ := dye_inj g
        rw [Nat.sub_add_cancel p] at h; exact no V h
      · exact cap x y V (h.trans (child _ _ _))
    exact ⟨weight f 9,by rw [if_neg hi]; omega,ih i f
      (fun x y V h => cap x y V (h.trans (child _ _ _)))⟩

theorem const_weight (b n : Nat) : weight (fun _ => b) n = n*b := by
  induction n with
  | zero => simp [weight]
  | succ n ih => rw [weight,ih,Nat.succ_mul]

def budget (m) := 9*(3*m+2)
theorem thin_budget (h : Thin m X) (e : tree U ≼ X) : Budget U (budget m) := by
  unfold budget; rw [← const_weight]
  exact from_caps _ _ (fun c d V w => thin_teeth h c d V (Emb.trans w e))
end Tree3.Rose

-- Tree3.Arms
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}
variable {l p q : Forest}

def dims (x y w : Nat) (i : Fin 3) :=
  if i.val=0 then x+1 else if i.val=1 then x+y+1 else x+y+w+1

def arms (c : Colour) (r : Shape) (x y w : Nat) : T :=
  bud c (fun i : Fin 3 => basic r (dims x y w i))

theorem arms_size (c r x y w) : mass (arms c r x y w) = 3*x+2*y+w+7 := by
  unfold arms; rw [mass,total,total,total,total]
  simp [basic_mass,dims]; omega

theorem arms_no (c r x y w) (q : Shape) (k) : ¬ arms c r x y w ⊑ₜ basic q k := by
  unfold basic; split
  · intro h; induction k with
    | zero => have := h.size; rw [arms_size,ray_mass] at this; omega
    | succ k ih =>
      rcases casesSub h with ⟨_,v⟩|⟨_,p⟩
      · exact ih v
      have := p.le; omega
  · intro h
    rcases casesSub h with ⟨j,v⟩|⟨_,_,_,f⟩
    · have : mass (arms c r x y w) ≤ mass (single q.leaf) := v.size; rw [arms_size,single_mass] at this; omega
    have u := (f 0).size
    change mass (basic r (x+1)) ≤ mass (single q.leaf) at u
    rw [basic_mass,single_mass] at u; omega

theorem arms_order (c r x y w a b j) (e : arms c r x y w ⊑ₜ arms c r a b j) :
    Lex3 x y w a b j := by
  rcases casesSub e with ⟨i,h⟩|⟨_,f,inj,u⟩
  · exact False.elim (arms_no _ _ _ _ _ _ _ h)
  have le : ∀ i, dims x y w i ≤ dims a b j (f i) := by
    intro i; have h := (u i).size; rw [basic_mass,basic_mass] at h; omega
  have onto : ∀ i, ∃ l, f l=i := by
    intro i
    have a : f 0 ≠ f 1 := fun e => (by decide : (0:Fin 3) ≠ 1) (inj _ _ e)
    have b : f 0 ≠ f 2 := fun e => (by decide : (0:Fin 3) ≠ 2) (inj _ _ e)
    have d : f 1 ≠ f 2 := fun e => (by decide : (1:Fin 3) ≠ 2) (inj _ _ e)
    by_cases h : f 0=i
    · exact ⟨0,h⟩
    by_cases g : f 1=i
    · exact ⟨1,g⟩
    exact ⟨2,by simp only [Fin.ext_iff] at *; omega⟩
  obtain ⟨i,k⟩ := onto 0
  have p := le i; rw [k] at p
  have x1 : x ≤ a := by
    change dims x y w i ≤ a+1 at p; unfold dims at p; repeat' first | omega | split at p
  have x2 : x+y ≤ a+b := by
    by_cases u : (f 1).val=2
    · have ne : (f 2).val ≠ 2 := fun h => (by decide : (1:Fin 3) ≠ 2)
        (inj _ _ (Fin.ext (u.trans h.symm)))
      have t : x+y+w+1 ≤ dims a b j (f 2) := le 2
      unfold dims at t; repeat' first | omega | split at t
    have t : x+y+1 ≤ dims a b j (f 1) := le 1
    unfold dims at t; repeat' first | omega | split at t
  have x3 : x+y+w+1 ≤ dims a b j (f 2) := le 2
  unfold Lex3; unfold dims at x3; repeat' first | omega | split at x3

def Hot (m : Nat) (U : T) := maxSize m < mass U

theorem hot_shape (h : Hot m U) : ∃ r, basic r m ⊑ₜ U := by
  have v : m < g (tree U) := by
    apply Nat.lt_of_not_ge; intro e
    have b := maxSize_bound _ e; change (tree U).total ≤ maxSize m at b
    rw [(realizes _).size] at b; exact Nat.not_le_of_gt h b
  obtain ⟨r,x⟩ := realize (tree U)
  exact ⟨r,(basic_real _ _).sub (realizes U) ((r.mono (Nat.le_of_lt v)).trans x)⟩

theorem thin_three (h : Thin m X) (e : tree (bud c a) ≼ X)
    (f : Fin 3 → Fin n) (inj : ∀ i j, f i=f j → i=j)
    (g : ∀ i, basic r m ⊑ₜ a (f i)) : False := by
  have v : tree (bud c (fun _ : Fin 3 => basic r m)) ≼ X :=
    Emb.trans (link (c:=c) (d:=c) rfl (a:=fun _ : Fin 3 => basic r m) (b:=a) ⟨f,inj,g⟩) e
  exact block h (arms c r) (by intro x y w; rw [arms_size]; omega) (arms_order _ _)
    (fun x y w => clip_node (fun i => basic_clip r _ _)) v

def fam (r : Shape) := (if r.line then 9 else 0) + dye r.root r.leaf
theorem fam_lt (r) : fam r < 18 := by
  have := dye_lt r.root r.leaf; unfold fam; split <;> omega
theorem fam_inj {r q} (e : fam r = fam q) : r=q := by
  have := dye_lt r.root r.leaf; have := dye_lt q.root q.leaf
  unfold fam at e
  have h : r.line=q.line := by
    cases x : r.line <;> cases y : q.line <;> simp only [x,y,Bool.false_eq_true,if_false,if_true] at e <;>
      first | rfl | omega
  rw [h] at e; obtain ⟨x,y⟩ := dye_inj (Nat.add_left_cancel e)
  cases r; cases q; congr

theorem hotCode (h : Thin m X) (e : tree (bud c a) ≼ X) :
    ∃ f : Fin n → Nat, (∀ i, f i < 36) ∧
      ∀ i j, Hot m (a i) → Hot m (a j) → f i=f j → i=j := by
  have p : ∀ i, ∃ r, Hot m (a i) → basic r m ⊑ₜ a i := by
    intro i; by_cases b : Hot m (a i)
    · obtain ⟨r,q⟩ := hot_shape b; exact ⟨_,fun _ => q⟩
    exact ⟨⟨false,0,0,by simp⟩,fun g => False.elim (b g)⟩
  let r := fun i => choose (p i)
  have v : ∀ i, Hot m (a i) → basic (r i) m ⊑ₜ a i := fun i => choose_spec (p i)
  let P := fun i => ∃ j : Fin n, j.val < (i : Fin n).val ∧ Hot m (a j) ∧ r j = r i
  let tag := fun i => 2*fam (r i) + if P i then 1 else 0
  have ne : ∀ i j, Hot m (a i) → Hot m (a j) → i.val < j.val → tag i ≠ tag j := by
    intro i j x y u f
    unfold tag at f
    have t : r i = r j := fam_inj (by split at f <;> split at f <;> omega)
    have q : P j := ⟨i,u,x,t⟩
    rw [if_pos q,t] at f
    have d : P i := by apply byContradiction; intro l; rw [if_neg l] at f; omega
    obtain ⟨k,b,l,w⟩ := d
    let g : Fin 3 → Fin n := fun d => if d.val=0 then k else if d.val=1 then i else j
    apply thin_three (r:=r i) h e g
    · intro x y eq; apply Fin.ext
      unfold g at eq; simp only [Fin.ext_iff] at eq
      repeat' first | omega | split at eq
    · intro d; unfold g; split
      · rw [← w]; exact v _ l
      split
      · exact v _ x
      · rw [t]; exact v _ y
  refine ⟨tag,fun i => by unfold tag; have := fam_lt (r i); split <;> omega,?_⟩
  intro i j x y f
  by_cases d : i.val<j.val
  · exact False.elim (ne i j x y d f)
  by_cases t : j.val<i.val
  · exact False.elim (ne j i y x t f.symm)
  exact Fin.ext (by omega)

noncomputable def markHot (m : Nat) (U : T) := if Hot m U then 1 else 0

theorem heat (h : Thin m X) (e : tree (grove c l) ≼ X) :
    value (markHot m) l ≤ 36 := by
  obtain ⟨f,g,i⟩ := hotCode h e
  have r : ∀ l : Forest, value (markHot m) l =
      count l.length (fun j => ∃ d : j<l.length, Hot m (l.get ⟨j,d⟩)) := by
    intro l
    induction l with
    | nil => simp [count,indices]
    | cons U l ih =>
      rw [value_cons,ih]; erw [count_step _ l.length]
      congr 1
      · simp [markHot]
      · apply congrArg (count l.length)
        funext j; apply propext
        exact ⟨fun ⟨a,b⟩ => ⟨Nat.succ_lt_succ a,b⟩,fun ⟨a,b⟩ => ⟨Nat.lt_of_succ_lt_succ a,b⟩⟩
  rw [r]
  apply count_out 36 (fun j => if d : j<l.length then f ⟨j,d⟩ else 0)
  · intro j d _; rw [dif_pos d]; exact g _
  · rintro x y b d ⟨_,u⟩ ⟨_,v⟩ eq
    rw [dif_pos b,dif_pos d] at eq
    exact congrArg Fin.val (i _ _ u v eq)

end Tree3.Rose

-- Tree3.Linear
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}
variable {l p q : Forest}

theorem size_g (e : tree U ≼ X) (v : basic r s ⊑ₜ U) : s ≤ g X :=
  BasicAt.le (X:=X) (n:=s) ⟨r,(v.back (basic_real _ _) (realizes _)).trans e⟩

theorem hit_le (e : tree (grove c l) ≼ X) (z) : hits z l ≤ g X :=
  size_g (r:=⟨false,c,z,by simp⟩) e (fan_iff.mpr (Or.inr ⟨rfl,Nat.le_refl _⟩))

theorem degree (e : tree (grove c l) ≼ X) : l.length ≤ 3*g X := by
  have aux : ∀ l : Forest, l.length ≤ hits 0 l + hits 1 l + hits 2 l := by
    intro p; induction p with
    | nil => exact Nat.zero_le _
    | cons U p ih =>
      have one : bit (root U) U = 1 := if_pos (at_root U)
      unfold hits at *
      rw [List.length_cons,value_cons,value_cons,value_cons]
      have t : root U=0 ∨ root U=1 ∨ root U=2 := by simp only [Fin.ext_iff]; omega
      rcases t with h|h|h <;> rw [h] at one <;> omega
  have := aux l; have := hit_le e 0; have := hit_le e 1; have := hit_le e 2; omega

theorem sum_hot (m R : Nat) (l : Forest) (b : ∀ v ∈ l, mass v ≤ R) :
    value mass l ≤ maxSize m*l.length + R*value (markHot m) l := by
  induction l with
  | nil => simp
  | cons U p ih =>
    have d := ih (fun x h => b x (List.mem_cons_of_mem U h))
    have := b U (by simp)
    rw [value_cons,value_cons,List.length_cons,Nat.mul_succ,Nat.mul_add,markHot]
    split
    · rw [Nat.mul_one]; omega
    · rename_i t; unfold Hot at t; omega

def coef (m p) := 100^p * (maxSize m+10)
theorem coef_ge (m p) : maxSize m + 10 ≤ coef m p :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<100))
theorem coef_step {p q} (h : q < p) (m) : 100 * coef m q ≤ coef m p := by
  unfold coef; rw [← Nat.mul_assoc,← Nat.pow_succ']
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

theorem linear_aux (thin : Thin m X) (e : tree U ≼ X) {p} (bd : Budget U p)
    (f : Nat → Nat) (lim : ∀ c : Colour, ¬ ray c (f c.val) ⊑ₜ U)
    (sz : weight f 3 ≤ 3*(g X+1)) :
    mass U ≤ coef m p * (g X+1) + weight f 3 := by
  induction U generalizing p f with
  | @bud c n a ih =>
    have base := coef_ge m p
    have pos : coef m p ≤ coef m p * (g X+1) := Nat.le_mul_of_pos_right (coef m p) (Nat.succ_pos (g X))
    have sub : ∀ i, tree (a i) ≼ X := fun i => Emb.trans (child _ _ _) e
    rw [Budget] at bd
    by_cases large : 2 ≤ n
    · have pp : 0 < p := by
        obtain ⟨_,h,_⟩ := bd ⟨0,by omega⟩; rw [if_pos large] at h; omega
      let C := coef m (p-1)
      have a1 : 100*C ≤ coef m p := coef_step (by omega) m
      have a2 : maxSize m+10 ≤ C := coef_ge _ _
      let R := (C+3)*(g X+1)
      have sm : ∀ i, mass (a i) ≤ R := by
        intro i
        obtain ⟨q,h,d⟩ := bd i
        rw [if_pos large] at h
        have small : coef m q ≤ C := Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 100) (by omega : q ≤ p-1))
        have j := ih i (sub i) d f (fun z l => lim z (l.trans (child _ _ _))) sz
        unfold R; rw [Nat.add_mul]
        exact Nat.le_trans j (Nat.add_le_add (Nat.mul_le_mul_right _ small) sz)
      have t := sum_hot m R (List.ofFn a) (by
        intro V v; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp v; exact sm i)
      have h : tree (grove c (List.ofFn a)) ≼ X := by rwa [as_bud]
      have u := Nat.mul_le_mul_left R (heat thin h)
      have v := Nat.mul_le_mul_left (maxSize m) (degree h)
      have w := Nat.mul_le_mul_right (g X+1) a1
      have y := Nat.mul_le_mul_right (g X+1) a2
      rw [Nat.mul_assoc 100] at w
      rw [Nat.add_mul,Nat.mul_succ (maxSize m)] at y
      rw [Nat.mul_left_comm] at v
      unfold R at u t; rw [Nat.add_mul] at u t
      rw [mass,← value_fn]
      omega
    cases n with
    | zero => rw [mass,total]; omega
    | succ n =>
      have hn : n=0 := by omega
      subst n
      obtain ⟨q,u,d⟩ := bd 0
      have l : coef m q ≤ coef m p := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide : 0<100) (by omega : q ≤ p))
      have lt : 0 < f c.val := by
        apply Nat.pos_of_ne_zero; intro z
        have v := lim c; rw [z] at v; exact v (at_root (bud c a))
      have drop := dec_weight f lt 3
      rw [if_pos c.isLt] at drop
      have ok : ∀ x : Colour, ¬ ray x (dec f c.val x.val) ⊑ₜ a 0 := by
        intro x t; rw [dec] at t; split at t
        · rename_i h; have eq := Fin.ext h; subst x
          apply lim c
          conv => lhs; rw [← Nat.sub_add_cancel lt]
          rw [ray,unary]; exact link rfl ⟨fun _ => 0,fun i j _ => Fin.ext (by omega),fun _ => t⟩
        exact lim x (t.trans (child _ _ 0))
      have ig := ih 0 (sub 0) d _ ok (by omega)
      have v := Nat.mul_le_mul_right (g X+1) l
      rw [mass,total,total]
      omega

def factor (m) := coef m (budget m) + 3
theorem linear (h : Thin m X) : X.total ≤ factor m * (g X+1) := by
  obtain ⟨U,u⟩ := parse X
  have e := (realizes _).into u
  have v := linear_aux h e (thin_budget h e) (fun _ => g X+1)
    (fun c l => Nat.not_succ_le_self (g X) (size_g (r:=⟨true,c,c,fun _ => rfl⟩)
      (s:=g X+1) e l)) (by rw [const_weight]; omega)
  rw [const_weight] at v
  rw [u.size,factor,Nat.add_mul]; exact v
end Tree3.Rose

-- Tree3.Change
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}
variable {l p q : Forest}

theorem restricted_changes (v : Restricted X) (l : 1 < X.n) (a : Real U X) :
    Changes U 2 := by
  obtain ⟨x,Y,ex,size,pal,no⟩ := v.resolve_left (Nat.not_le_of_gt l)
  let d := Y.col 0
  let z := Y.col 1
  have dx : d ≠ x := pal 0 (Nat.zero_le _)
  have zx : z ≠ x := pal 1 (by omega)
  have ok : ∀ V, tree V ≼ X → Changes V 2 ∧ (root V = d → Changes V 1) ∧ root V ≠ x := by
    intro V; induction V with
    | bud c f ih =>
      intro e
      obtain ⟨g,A,p,s,r⟩ := opened c f
      have exc : ∀ i, i ≤ (tree (bud c f)).n → (tree (bud c f)).col i ≠ x := by
        obtain ⟨u,b,_,q,_⟩ := e
        intro i h; rw [← q _ h]; exact ex _ (b i h)
      have cx : c ≠ x := g ▸ exc 0 (Nat.zero_le _)
      have t : c=d → Changes (bud c f) 1 := by
        intro w
        rw [Changes]; intro i
        have monoA : Pure ((A i).col 0) (A i) := by
          have avoid : ∀ j, j ≤ (A i).n → (A i).col j ≠ z ∧ (A i).col j ≠ x := by
            intro j h
            rw [← s.col _ _ h]
            exact ⟨fun b => no ((pair_into size (g.trans w) (s.pos _ _ h)
              (s.bd _ _ h) b).trans e),exc _ (s.bd _ _ h)⟩
          intro j h
          have u := avoid j h; have v := avoid 0 (Nat.zero_le _)
          simp only [Fin.ext_iff,ne_eq] at zx u v ⊢; omega
        have col : Mono ((A i).col 0) (f i) := monoA.pull ((realizes _).into (r i))
        exact ⟨0,by split <;> omega,col.steady⟩
      refine ⟨?_,t,cx⟩
      by_cases q : c=d
      · have y := t q; rw [Changes] at y ⊢
        intro i; obtain ⟨j,h,b⟩ := y i; exact ⟨j,by omega,b⟩
      rw [Changes]; intro i
      obtain ⟨b,w,u⟩ := ih i (Emb.trans (child _ _ _) e)
      by_cases y : root (f i)=d
      · exact ⟨1,by split <;> omega,w y⟩
      have eq : root (f i)=c := by simp only [ne_eq,Fin.ext_iff] at q cx u y dx ⊢; omega
      exact ⟨2,by rw [if_pos eq]; omega,b⟩
  exact (ok U ((realizes _).into a)).1

theorem Mat.cancel (h : Mat (U::l) (V::p)) (e : V ⊑ₜ U) : Mat l p := by
  obtain ⟨f,i,a⟩ := h
  let u : Fin (l.length+1) → Fin (p.length+1) := f
  let v := fun j : Fin l.length => if u j.succ=0 then u 0 else u j.succ
  have pos : ∀ j, v j ≠ 0 := by
    intro j; unfold v; split
    · rename_i d; intro q
      exact Fin.succ_ne_zero j (i _ _ (d.trans q.symm))
    · assumption
  have inj : ∀ j k, v j=v k → j=k := by
    intro j k q; unfold v at q
    split at q <;> split at q
    · rename_i x y; exact Fin.succ_inj.mp (i _ _ (x.trans y.symm))
    · exact False.elim (Fin.succ_ne_zero k (i _ _ q.symm))
    · exact False.elim (Fin.succ_ne_zero j (i _ _ q))
    · exact Fin.succ_inj.mp (i _ _ q)
  let g := fun j => (⟨(v j).val-1,by have := pos j; omega⟩ : Fin p.length)
  have eq : ∀ j, (g j).succ = v j := by
    intro j; have t := pos j; apply Fin.ext; unfold g; simp only [Fin.val_succ]
    have : (v j).val ≠ 0 := fun q => t (Fin.ext q); omega
  refine ⟨g,fun j k d => inj j k ((eq _).symm.trans ((congrArg Fin.succ d).trans (eq _))),?_⟩
  intro j
  change l.get j ⊑ₜ (V::p).get (g j).succ
  rw [eq]; unfold v; split
  · rename_i y
    have w : l.get j ⊑ₜ (V::p).get (u j.succ) := a j.succ
    rw [y] at w
    exact w.trans (e.trans (a (0:Fin (l.length+1))))
  · exact a j.succ

theorem Iso.head_eq (h : Iso U V) : root U = root V := by
  cases U; cases V; exact h.children.1

theorem grove_cancel {Z} (h : Iso (grove c (U::l)) (grove d (V::p))) (a : Iso U V)
    (e : W ⊑ₜ Z) : grove c (W::l) ⊑ₜ grove d (Z::p) := by
  have f : Mat (U::l) (V::p) := (link_only h.1 (Nat.le_of_eq h.size.symm)).2
  exact link h.children.1 (Mat.push e (f.cancel a.2))
end Tree3.Rose

-- Tree3.Labels
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}
variable {l p q : Forest}

def Direct (U V : T) := ∃ c l, Iso U (grove c (V::l))
theorem Direct.exchange (a : Iso U V) : Direct U = Direct V := by
  funext B; apply propext
  constructor
  · rintro ⟨c,l,e⟩; exact ⟨c,l,a.sym.trans e⟩
  · rintro ⟨c,l,e⟩; exact ⟨c,l,a.trans e⟩

def Labels (m : Nat) (P : T → Prop) (f : T → Nat) :=
  (∀ B, f B < 36) ∧ ∀ B C, P B → P C → Hot m B → Hot m C → f B=f C → Iso B C

theorem label_exists (h : Thin m X) (v : tree U ≼ X) :
    ∃ f, Labels m (Direct U) f := by
  cases U with
  | @bud c n a =>
    obtain ⟨g,b,inj⟩ := hotCode h v
    have get : ∀ B, Direct (bud c a) B → ∃ i, Iso B (a i) := by
      rintro B ⟨d,l,e⟩
      obtain ⟨i,y⟩ := e.sym.child (0:Fin (l.length+1))
      exact ⟨i,y⟩
    let i := fun B (p : Direct (bud c a) B) => choose (get B p)
    let f := fun B => if p : Direct (bud c a) B then g (i B p) else 0
    refine ⟨f,fun B => by unfold f; split; exact b _; omega,?_⟩
    intro B C p q x y e
    have r : Iso B (a (i B p)) := choose_spec (get B p)
    have s : Iso C (a (i C q)) := choose_spec (get C q)
    unfold f at e; rw [dif_pos p,dif_pos q] at e
    have t := inj _ _ (show Hot m (a (i B p)) by unfold Hot; rw [← r.size]; exact x)
      (show Hot m (a (i C q)) by unfold Hot; rw [← s.size]; exact y) e
    rw [t] at r; exact r.trans s.sym

noncomputable def codeAt (m : Nat) (P : T → Prop) :=
  if h : ∃ f, Labels m P f then choose h else fun _ => (0:Nat)

theorem codeAt_ok (h : Thin m X) (v : tree U ≼ X) :
    Labels m (Direct U) (codeAt m (Direct U)) := by
  rw [codeAt,dif_pos (label_exists h v)]; exact choose_spec _

def variety (m : Nat) := Coding.limit (maxSize m)
noncomputable def smallID (m : Nat) (U : T) := Coding.code (maxSize m) (tree U)
theorem small_bd (h : ¬Hot m U) : smallID m U < variety m := by
  have e := (realizes U).size; unfold Tree.total at e
  exact Coding.code_lt (by unfold Hot at h; omega)
theorem small_same (a : ¬Hot m U) (b : ¬Hot m V) (e : smallID m U = smallID m V) :
    Iso U V := by
  have u := (realizes U).size; have v := (realizes V).size; unfold Tree.total at u v
  unfold Hot at *
  exact ⟨Coding.code_emb (by omega) (by omega) e,Coding.code_emb (by omega) (by omega) e.symm⟩

theorem Iso.hits_eq (h : Iso (grove c l) (grove d p)) (z) : hits z l = hits z p := by
  have aux : ∀ {c d l p}, Iso (grove c l) (grove d p) → hits z l ≤ hits z p := by
    intro c d l p f
    have t : Pairs Sub l.get p.get := (link_only f.1 (Nat.le_of_eq f.size.symm)).2
    exact fan_link.mp ((fan_link.mpr (Nat.le_refl (hits z l))).trans t)
  exact Nat.le_antisymm (aux h) (aux h.sym)
end Tree3.Rose

-- Tree3.Undo
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}
variable {l p q : Forest}

variable {j i u v : Nat} {A B C D : T}
def nextIndex (r : Shape) (c : Colour) (s : Nat) :=
  s - if r.line = true ∧ c=r.root then 1 else 0

noncomputable def stepTag (m : Nat) (c : Colour) (V : T) (l : Forest) (t : Nat) :=
  if l.length=0 then t+(if root V=c then 0 else 1)
  else variety m + 1 + (36*t + codeAt m (Direct (grove c (V::l))) V)

theorem Iso.arities (e : Iso (grove c l) (grove d p)) : l.length=p.length :=
  e.children.2.1

theorem stepTag_eq
    (ok : Labels m (Direct (grove c (V::l))) (codeAt m (Direct (grove c (V::l)))))
    (h : Iso (grove c (V::l)) (grove d (W::p))) (a : Hot m V) (b : Hot m W)
    (eq : stepTag m c V l u = stepTag m d W p v) : Iso V W ∧ u=v := by
  have len := h.arities; simp only [List.length_cons] at len
  have cd : c=d := h.head_eq; subst d
  unfold stepTag at eq
  by_cases x : l.length=0
  · have y : p.length=0 := by omega
    rw [if_pos x,if_pos y] at eq
    obtain ⟨j,r⟩ := h.child (0:Fin (l.length+1))
    have z : j.val=0 := by have t : j.val < p.length+1 := j.isLt; omega
    have q : j=(0:Fin (p.length+1)) := Fin.ext z
    rw [q] at r
    have i : Iso V W := r
    rw [i.head_eq] at eq; exact ⟨i,by omega⟩
  rw [if_neg x,if_neg (by omega),← Direct.exchange h] at eq
  obtain ⟨e,k⟩ := pack_eq (ok.1 V) (ok.1 W) (Nat.add_left_cancel eq)
  exact ⟨ok.2 _ _ ⟨c,l,Sub.refl _,Sub.refl _⟩ ⟨c,p,h⟩ a b k,e⟩

theorem Iso.run (p : Iso U V) (c n) : Iso (run c n U) (run c n V) :=
  ⟨run_sub p.1 (Nat.le_refl n),run_sub p.2 (Nat.le_refl n)⟩

theorem run_ray (h : ray c s ⊑ₜ U) (j) : ray c (s+j) ⊑ₜ run c j U := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [← Nat.add_assoc,ray,run]
    exact link rfl ⟨id,fun _ _ e => e,fun _ => ih⟩

theorem MaxR.same (h : MaxR r s U) (e : Iso U V) : MaxR r s V :=
  ⟨h.1.trans e.1,fun v => h.2 (v.trans e.2)⟩

theorem restore_length (h : MaxR r s U) (g : MaxR r s W)
    (line : r.line=true) (x : Iso U (run r.root j A))
    (y : Iso W (run r.root i B)) (e : Iso A B) : j=i := by
  have aux : ∀ {n k}, MaxR r s (run r.root n B) → MaxR r s (run r.root k B) → n ≤ k := by
    intro n k p q
    apply Nat.le_of_not_lt; intro t
    have a := q.1
    have b := p.2
    rw [basic,if_pos line] at a b
    apply b
    have w : ray r.root (s+1) ⊑ₜ run r.root (k+1) B :=
      link rfl ⟨id,fun _ _ e => e,fun _ => a⟩
    exact w.trans (run_sub (Sub.refl _) (by omega))
  have p := h.same (x.trans (e.run _ _))
  have q := g.same y
  exact Nat.le_antisymm (aux p q) (aux q p)

theorem copies_le (t : Nat) (e : U ⊑ₜ V) (h : Mat l p) :
    Mat (List.replicate t U ++ l) (List.replicate t V ++ p) := by
  induction t with
  | zero => exact h
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append]
    exact Mat.push e ih

theorem restore_branch (a : Iso U V) (b : Iso (grove c l) (grove d p)) (j) :
    Iso (grove c (List.replicate j U ++ l)) (grove d (List.replicate j V ++ p)) := by
  have m : Mat l p := (link_only b.1 (Nat.le_of_eq b.size.symm)).2
  have n : Mat p l := (link_only b.2 (Nat.le_of_eq b.size)).2
  exact ⟨link b.children.1 (copies_le _ a.1 m),link b.sym.children.1 (copies_le _ a.2 n)⟩

inductive Undo (m : Nat) (r : Shape) : Nat → T → T → Nat → Nat → Prop where
  | path {s j A B} : r.line=true → root B=r.root → MaxR r s A →
      Iso A (run r.root j B) → Undo m r s A B j 0
  | bunch {s j A B} {l : Forest} {c} : r.line=false → 2 ≤ l.length → ¬Hot m B →
      hits r.leaf l+j=s → Iso A (grove c (List.replicate j B ++ l)) →
      Undo m r s A (grove c l) j (smallID m B)
  | step {s j A B D c l t} : Iso A (grove c (D::l)) → Hot m B →
      Labels m (Direct (grove c (B::l))) (codeAt m (Direct (grove c (B::l)))) →
      (r.line=true → 0 < stepTag m c B l t) →
      Undo m r (nextIndex r c s) D B j t →
      Undo m r s A (grove c (B::l)) j (stepTag m c B l t)

theorem tags_diff (v : 2 ≤ l.length) (q : Iso (grove c l) (grove d (U::p)))
    (x : ¬ Hot m W) : smallID m W ≠ stepTag m d U p t := by
  have len := q.arities; rw [List.length_cons] at len
  rw [stepTag,if_neg (by omega)]
  have := small_bd x; omega

theorem Undo.recover (x : Undo m r s A B j u) (y : Undo m r s C D i v) (e : Iso B D)
    (f : u=v) : Iso A C ∧ j=i := by
  induction x generalizing i v C D with
  | @path s j A B h _ a g =>
    cases y with
    | path _ _ b p =>
      have t := restore_length a b h g p e
      subst i; exact ⟨g.trans ((e.run _ _).trans p.sym),rfl⟩
    | bunch b => simp [h] at b
    | step _ _ _ nz => have := nz h; omega
  | @bunch s j A B l c h len b num z =>
    cases y with
    | path b => simp [h] at b
    | bunch _ _ g n o =>
      have w := e.hits_eq r.leaf
      have t : j=i := by omega
      subst i
      exact ⟨z.trans ((restore_branch (small_same b g f) e j).trans o.sym),rfl⟩
    | step => exact False.elim (tags_diff len e b f)
  | @step s j A B J c l t a b label nz _ ih =>
    cases y with
    | path h => have := nz h; omega
    | bunch _ len g => exact False.elim (tags_diff len e.sym g f.symm)
    | @step _ _ _ H I d p w g h _ _ z =>
      obtain ⟨v,l⟩ := stepTag_eq label e b h f
      have u : c=d := e.head_eq
      subst d
      obtain ⟨o,eq⟩ := ih z v l
      exact ⟨a.trans ((show Iso _ _ from ⟨grove_cancel e v o.1,
        grove_cancel e.sym v.sym o.2⟩).trans g.sym),eq⟩

end Tree3.Rose

-- Tree3.Safe
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}
variable {l p q : Forest}

variable {j i u v : Nat} {A B C D : T}
def Safe (U V : T) := ∀ q k, V ⊑ₜ basic q k → ∃ a, U ⊑ₜ basic q a

theorem many_not_ray (h : 2 ≤ l.length) : ¬grove c l ⊑ₜ ray d k := by
  intro e; induction k with
  | zero =>
    have := e.size; rw [ray_mass,grove_mass] at this
    have := count_cost l; omega
  | succ k ih =>
    rcases casesSub e with ⟨_,v⟩|⟨_,q⟩
    · exact ih v
    have a : l.length ≤ 1 := q.le; omega

theorem fan_root (h : grove c l ⊑ₜ fan d z k) (ne : 0<l.length) :
    c=d ∧ ∀ A ∈ l, A ⊑ₜ single z := by
  rcases casesSub h with ⟨_,v⟩|⟨u,_,_,t⟩
  · have a : mass (grove c l) ≤ mass (single z) := v.size
    rw [grove_mass,single_mass] at a; have := count_cost l; omega
  · refine ⟨u,?_⟩
    intro A b; obtain ⟨i,rfl⟩ := List.get_of_mem b; exact t i

theorem fits_fan (h : ∀ A ∈ l, A ⊑ₜ single z) : grove c l ⊑ₜ fan c z l.length :=
  link rfl ⟨id,fun _ _ e => e,fun i => h _ (l.get_mem i)⟩

theorem label_ray (h : bud c a ⊑ₜ ray d k) : c=d := by
  induction k with
  | zero =>
    rcases casesSub h with ⟨j,_⟩|⟨u,_⟩
    · exact Fin.elim0 j
    exact u
  | succ k ih =>
    rcases casesSub h with ⟨_,v⟩|⟨u,_⟩
    · exact ih v
    exact u

theorem one_branch (e : grove c [U] ⊑ₜ ray d k) : c=d := label_ray e
theorem grove_unary (c U) : grove c [U] = unary c U := by
  have a : [U].get = fun _ => U := by
    funext i; have : i = (0:Fin 1) := Fin.ext (by have u : i.val < 1 := i.isLt; simp)
    subst i; rfl
  exact congrArg (fun f => bud c f) a

theorem path_safe (e : Iso U (run c j V)) (start : root V=c)
    (w : ∃ d A, V=unary d A ∧ 1<mass A) : Safe U V := by
  intro q k h
  obtain ⟨d,A,rfl,a⟩ := w
  unfold basic at h ⊢; split at h
  · rename_i r; simp only [r,if_true]
    have eq : c=q.root := start.symm.trans (label_ray h)
    subst c
    rw [show root (unary d A)=q.root from eq] at e
    have ch : run q.root j (ray q.root k) = ray q.root (k+j) := by
      clear e
      induction j with
      | zero => rfl
      | succ j ih => rw [run,← Nat.add_assoc,ray,ih]
    refine ⟨k+j,e.1.trans ?_⟩; rw [← ch]; exact run_sub h (Nat.le_refl _)
  · rw [← grove_unary] at h
    have l := ((fan_root h (by simp)).2 A (by simp)).size
    rw [single_mass] at l; omega

theorem branch_safe (e : Iso U (grove c (List.replicate j A ++ l)))
    (w : ∃ V ∈ l, Iso A V) (two : 2 ≤ l.length) : Safe U (grove c l) := by
  intro q k h
  unfold basic at h ⊢
  split at h
  · exact False.elim (many_not_ray two h)
  · rename_i t; simp only [t,Bool.false_eq_true,if_false]
    obtain ⟨rfl,ok⟩ := fan_root h (by omega)
    refine ⟨_, e.1.trans (fits_fan ?_)⟩
    intro B v
    rcases List.mem_append.mp v with v|v
    · obtain ⟨V,d,r⟩ := w
      have eq := (List.mem_replicate.mp v).2
      subst B; exact r.1.trans (ok _ d)
    exact ok _ v

theorem step_safe (e : Iso U (grove c (A::l))) (b : 1<mass B) (s : Safe A B) :
    Safe U (grove c (B::l)) := by
  intro q k h
  have u := s q k ((under c (by simp : B ∈ B::l)).trans h)
  obtain ⟨j,r⟩ := u
  unfold basic at h r ⊢
  split at h
  · rename_i v; simp only [v,if_true] at r ⊢
    have lt : (B::l).length < 2 := Nat.lt_of_not_ge (fun t => many_not_ray t h)
    rw [List.length_cons] at lt
    have z : l=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst l; rw [grove_unary] at e
    have eq := one_branch h; subst c
    exact ⟨j+1,e.1.trans (link rfl ⟨id,fun _ _ t => t,fun _ => r⟩)⟩
  · have l := ((fan_root h (by simp)).2 B (by simp)).size
    rw [single_mass] at l; omega

theorem Undo.zero (h : Undo m r s A B j 0) (a : r.line=true) :
    root B=r.root ∧ Iso A (run r.root j B) := by
  generalize k : (0:Nat)=v at h
  cases h with
  | path _ e _ g => exact ⟨e,g⟩
  | bunch e => simp [a] at e
  | step _ _ _ b => have := b a; omega

theorem run_unary (c j U) : run c j (unary c U) = unary c (run c j U) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [run,ih]; rfl

theorem Undo.lift (h : Undo m r (nextIndex r c s) A B j t) (v : Iso U (grove c (A::l)))
    (b : Hot m B) (lab : Labels m (Direct (grove c (B::l))) (codeAt m (Direct (grove c (B::l)))))
    (x : MaxR r s U) : Undo m r s U (grove c (B::l)) j (stepTag m c B l t) := by
  by_cases d : r.line=true → 0 < stepTag m c B l t
  · exact Undo.step v b lab d h
  have line : r.line=true := by cases f : r.line <;> simp_all
  have z : stepTag m c B l t = 0 := Nat.eq_zero_of_not_pos (fun p => d (fun _ => p))
  rw [z]; unfold stepTag at z; split at z
  · rename_i len
    have ll := List.eq_nil_of_length_eq_zero len; subst l
    have tt : t=0 := by omega
    subst t
    obtain ⟨p,q⟩ := h.zero line
    have col : root B=c := by split at z <;> first | assumption | omega
    have g := col.symm.trans p
    rw [g] at v ⊢
    rw [grove_unary] at v ⊢
    refine Undo.path line rfl x ?_
    rw [run_unary]
    exact v.trans (q.run _ 1)
  · omega
end Tree3.Rose

-- Tree3.Bunch
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}
variable {l p q : Forest}

variable {j i u v : Nat} {A B C D : T}
noncomputable def eligible (m : Nat) (z : Colour) (k : Nat) (V : T) :=
  if ¬Hot m V ∧ single z ⊑ₜ V ∧ smallID m V < k then 1 else 0
noncomputable def bucket (m : Nat) (z : Colour) (k : Nat) (V : T) :=
  if ¬Hot m V ∧ single z ⊑ₜ V ∧ smallID m V = k then 1 else 0

theorem full_count (m z l) : hits z l ≤ value (markHot m) l +
    value (eligible m z (variety m)) l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons U l ih =>
    have u : bit z U ≤ markHot m U + eligible m z (variety m) U := by
      unfold bit markHot eligible
      split
      · rename_i d; by_cases t : Hot m U
        · rw [if_pos t]; omega
        rw [if_pos (And.intro t (And.intro d (small_bd t)))]; omega
      omega
    unfold hits at *; rw [value_cons,value_cons,value_cons]; omega

theorem fill (m z k l) : value (eligible m z (k+1)) l =
    value (eligible m z k) l + value (bucket m z k) l := by
  induction l with
  | nil => rfl
  | cons U l ih =>
    have e : eligible m z (k+1) U = eligible m z k U + bucket m z k U := by
      unfold eligible bucket
      by_cases a : ¬Hot m U <;> by_cases b : single z ⊑ₜ U <;>
        simp [a,b] <;> repeat' first | omega | split
    rw [value_cons,value_cons,value_cons,ih,e]; omega

theorem find_bucket (m z k l j) (e : k*j < value (eligible m z k) l) :
    ∃ i, j < value (bucket m z i) l := by
  induction k with
  | zero =>
    have h : value (eligible m z 0) l = 0 := by
      clear e; induction l with
      | nil => rfl
      | cons U l ih => rw [value_cons,ih,eligible,if_neg (by omega)]
    omega
  | succ k ih =>
    rw [fill,Nat.succ_mul] at e
    by_cases u : j < value (bucket m z k) l
    · exact ⟨k,u⟩
    exact ih (by omega)

theorem select_bucket (m z i l) : ∃ q p : Forest, l.Perm (q++p) ∧
    q.length = value (bucket m z i) l ∧
    ∀ A ∈ q, ¬Hot m A ∧ single z ⊑ₜ A ∧ smallID m A = i := by
  induction l with
  | nil => exact ⟨[],[],List.Perm.refl _,rfl,by simp⟩
  | cons U l ih =>
    obtain ⟨q,p,e,t,g⟩ := ih
    by_cases a : ¬Hot m U ∧ single z ⊑ₜ U ∧ smallID m U = i
    · refine ⟨U::q,p,e.cons _,by rw [List.length_cons,t,value_cons,bucket,if_pos a]; omega,?_⟩
      intro V b; rcases List.mem_cons.mp b with rfl|d
      · exact a
      exact g _ d
    exact ⟨q,U::p,(e.cons U).trans List.perm_middle.symm,
      by rw [value_cons,bucket,if_neg a,t,Nat.zero_add],g⟩

theorem copies_iso (c) (h : ∀ V ∈ q, Iso V A) (l) :
    Iso (grove c (q++l)) (grove c (List.replicate q.length A ++ l)) := by
  have r : ∀ V ∈ List.replicate q.length A, Iso V A := by
    intro V v; rw [(List.mem_replicate.mp v).2]; exact ⟨Sub.refl _,Sub.refl _⟩
  exact ⟨link rfl (Mat.batch (Sub.refl _) h r (by simp) (Mat.refl _)),
    link rfl (Mat.batch (Sub.refl _) r h (by simp) (Mat.refl _))⟩

theorem hits_replicate (j) (e : single z ⊑ₜ A) :
    hits z (List.replicate j A ++ p) = j+hits z p := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append]
    unfold hits at *
    rw [value_cons,bit,if_pos e,ih]; omega

theorem bunch (m z j c l) (e : variety m*j+36 < hits z l)
    (ht : value (markHot m) l ≤ 36) (long : 2+j ≤ hits z l) :
    ∃ A p, ¬Hot m A ∧ 2 ≤ p.length ∧ (∃ B ∈ p, Iso A B) ∧
      Iso (grove c l) (grove c (List.replicate j A ++ p)) ∧ hits z p+j = hits z l := by
  obtain ⟨i,u⟩ := find_bucket m z (variety m) l j (by have := full_count m z l; omega)
  obtain ⟨q,d,f,v,t⟩ := select_bucket m z i l
  have le : j<q.length := by omega
  let A := q[j]
  have a := t A (List.getElem_mem le)
  let p := q.drop j ++ d
  have all : ∀ B ∈ q.take j, Iso B A := by
    intro B x; have b := t _ (List.mem_of_mem_take x)
    exact small_same b.1 a.1 (b.2.2.trans a.2.2.symm)
  have pos : A ∈ p := List.mem_append_left _ (by
    have h : 0<(q.drop j).length := by rw [List.length_drop]; omega
    have g := List.getElem_mem h; rw [List.getElem_drop] at g; exact g)
  have w := copies_iso c all p
  have r : q.take j ++ p = q ++ d := by unfold p; rw [← List.append_assoc,List.take_append_drop]
  rw [r,List.length_take,Nat.min_eq_left (Nat.le_of_lt le)] at w
  have y := (move c f).trans w
  have z' := y.hits_eq z
  rw [hits_replicate j a.2.1] at z'
  exact ⟨A,p,a.1,by have := hits_length z p; omega,⟨A,pos,Sub.refl _,Sub.refl _⟩,y,by omega⟩
end Tree3.Rose

-- Tree3.Cuts
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}
variable {l p q : Forest}

variable {j u v : Nat} {A B : T}
def radix (m b : Nat) := 100^b * (variety m+2)
theorem radix_base (m b) : variety m+2 ≤ radix m b :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<100))
theorem radix_mono {b v} (p : v ≤ b) (m) : radix m v ≤ radix m b :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) p)
theorem radix_step {b v} (p : v<b) (m) : 100*radix m v ≤ radix m b := by
  rw [radix,← Nat.mul_assoc,← Nat.pow_succ']
  exact radix_mono p _

def need (m b j : Nat) := (maxSize m + variety m + 100 + b)*(j+3)
theorem enough {b} (u : need m b j ≤ s) :
    maxSize m+j+4 ≤ s ∧ variety m*j+36 < s := by
  unfold need at u
  have x := Nat.le_mul_of_pos_right (maxSize m) (Nat.succ_pos (j+2))
  change maxSize m ≤ maxSize m*(j+3) at x
  have y := Nat.mul_le_mul_left (variety m) (Nat.le_add_right j 3)
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul] at u; omega

def Plan (m b j s : Nat) (r : Shape) (U : T) :=
  ∃ V t, V ⊑ₜ U ∧ Safe U V ∧ maxSize m + 2 ≤ mass V ∧ root U = root V ∧
    t < radix m b ∧ Undo m r s U V j t

def Stop (r : Shape) (j : Nat) (U : T) :=
  r.line=true ∧ ∃ A, U=run r.root (j+2) A

theorem stop_plan {b} (stop : Stop r j U) (h : MaxR r s U) (large : need m b j ≤ s) :
    Plan m b j s r U := by
  obtain ⟨line,A,rfl⟩ := stop
  let V := run r.root 2 A
  have e : run r.root (j+2) A = run r.root j V := by
    clear h large
    induction j with
    | zero => rfl
    | succ j ih =>
      change unary r.root (run r.root (j+2) A) = unary r.root (run r.root j V)
      rw [ih]
  have y : Iso (run r.root (j+2) A) (run r.root j V) := by rw [e]; exact ⟨Sub.refl _,Sub.refl _⟩
  have w : ∃ d W, V=unary d W ∧ 1<mass W :=
    ⟨_,unary r.root A,rfl,by rw [unary_mass]; have := positive A; omega⟩
  have p := h.1.size; rw [basic_mass,e,run_mass] at p
  have := (enough large).1; have := radix_base m b
  exact ⟨V,0,(run_down _ _ _).trans y.2,path_safe y rfl w,by omega,rfl,by omega,
    Undo.path line rfl h y⟩

theorem skip_all (p l : Forest) : Mat l (p++l) := by
  induction p with
  | nil => exact Mat.refl _
  | cons _ _ ih => exact Mat.skip _ ih

theorem bunch_plan {b} (f : r.line=false) (v : Thin m X) (e : tree (bud c a) ≼ X)
    (large : need m b j ≤ s) (hs : hits r.leaf (List.ofFn a) = s) :
    Plan m b j s r (bud c a) := by
  have p := enough large
  have d : tree (grove c (List.ofFn a)) ≼ X := by rwa [as_bud]
  obtain ⟨A,q,t,n,w,g,l⟩ := bunch m r.leaf j c (List.ofFn a) (by omega)
    (heat v d) (by omega)
  rw [as_bud] at g
  have h := Nat.le_trans (hits_length r.leaf q) (count_cost _)
  have := small_bd t; have := radix_base m b
  exact ⟨grove c q,_,(show grove c q ⊑ₜ grove c (List.replicate j A ++ q) from
    link rfl (skip_all _ _)).trans g.2,branch_safe g w n,by rw [grove_mass]; omega,
    rfl,by omega,Undo.bunch f n t (by omega) g⟩

theorem MaxR.action (x : MaxR r s (bud c a)) (large : 0<s) :
    (r.line=false ∧ hits r.leaf (List.ofFn a)=s) ∨
    ∃ i, MaxR r (nextIndex r c s) (a i) := by
  obtain ⟨u,v⟩ := x
  unfold basic at u v
  cases f : r.line
  · rw [if_neg (by simp [f])] at u v
    rw [← as_bud c a] at u v
    rcases fan_iff.mp u with ⟨A,w,t⟩|⟨eq,l⟩
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp w
      right; refine ⟨i,?_⟩
      have r1 : nextIndex r c s = s := by simp [nextIndex,f]
      rw [r1,MaxR,basic,basic,if_neg (by simp [f]),if_neg (by simp [f])]
      rw [as_bud] at v
      exact ⟨t,fun h => v (h.trans (child _ _ _))⟩
    exact Or.inl ⟨rfl,Nat.le_antisymm
      (Nat.le_of_not_lt (fun h => v (fan_iff.mpr (Or.inr ⟨eq,h⟩)))) l⟩
  · rw [if_pos f] at u v; right
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt large)
    obtain ⟨i,t⟩ := ray_at u
    refine ⟨i,?_⟩
    simp only [MaxR,basic,f,if_true,nextIndex,true_and]
    refine ⟨t,?_⟩; intro w; apply v; apply ray_up (i:=i)
    rwa [show k.succ+1-(if c=r.root then 1 else 0) = k.succ-(if c=r.root then 1 else 0)+1
      by split <;> omega]
end Tree3.Rose

-- Tree3.Descent
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}
variable {l p q : Forest}

variable {j P Q v w D : Nat}
def Guard (r : Shape) (j D : Nat) (U:T) :=
  D=j+2 ∨ (r.line=true → ∀ A, U ≠ run r.root (D+1) A)

theorem pay_step {i : Fin n}
    (pay : v+(if 2≤n then 1 else 0) ≤ P)
    (toll : w+(if root (a i)=c then 0 else 1) ≤ Q)
    (free : Guard r j D (bud c a)) (go : ¬Stop r j (bud c a))
    (large : need m (P+Q) j+D ≤ s) :
    ∃ D', Guard r j D' (a i) ∧ need m (v+w) j+D' ≤ nextIndex r c s := by
  unfold nextIndex
  by_cases h : v+w<P+Q
  · have inc := Nat.mul_le_mul_right (j+3) (show
      (maxSize m+variety m+100+(v+w))+1 ≤ maxSize m+variety m+100+(P+Q) by omega)
    rw [Nat.succ_mul] at inc
    refine ⟨j+2, Or.inl rfl,?_⟩
    unfold need at large ⊢
    split <;> omega
  have eq : v+w=P+Q := by omega
  have len : n=1 := by have := i.isLt; split at pay <;> omega
  have col : root (a i)=c := by split at toll <;> first | assumption | omega
  rw [eq]
  split
  · rename_i h1
    obtain ⟨line,rfl⟩ := h1
    have single : bud r.root a = unary r.root (a i) := by
      subst n
      exact congrArg (bud r.root) (funext (fun t => congrArg a (Fin.ext (by omega))))
    have block : ∀ A, bud r.root a ≠ run r.root (D+1) A := by
      rcases free with e|e
      · subst D; intro A x
        apply go; refine ⟨line,unary r.root A,?_⟩
        rw [run_unary]; exact x
      exact e line
    have pos : 0<D := by
      apply Classical.byContradiction; intro h
      have e : D=0 := by omega
      subst D; exact block (a i) single
    refine ⟨D-1,Or.inr ?_,by omega⟩
    intro _ A e
    rw [show D-1+1=D by omega] at e
    apply block A
    rw [single,e]; rfl
  · rename_i h1
    refine ⟨0,Or.inr ?_,by omega⟩
    intro f A e
    exact h1 ⟨f,col.symm.trans (congrArg root e)⟩


theorem plan_aux (thin : Thin m X) (e : tree U ≼ X) (mx : MaxR r s U)
    (bd : Budget U P) (col : Changes U Q) (free : Guard r j D U)
    (lg : need m (P+Q) j+D ≤ s) : Plan m (P+Q) j s r U := by
  induction U generalizing s P Q D with
  | @bud c n a ih =>
    by_cases stop : Stop r j (bud c a)
    · exact stop_plan stop mx (by omega)
    have sz := (enough (show need m (P+Q) j ≤ s by omega)).1
    rcases mx.action (by omega) with ⟨line,hits⟩ | ⟨i,h⟩
    · exact bunch_plan line thin e (by omega) hits
    rw [Budget] at bd; rw [Changes] at col
    obtain ⟨v,pay,b⟩ := bd i
    obtain ⟨w,toll,u⟩ := col i
    obtain ⟨D',fr,lg'⟩ := pay_step pay toll free stop lg
    have sub : tree (a i) ≼ X := Emb.trans (child c a i) e
    obtain ⟨V,t,inside,safe,hv,roots,lt,undo⟩ := ih i sub h b u fr lg'
    obtain ⟨l,iso,perm⟩ := move_out c (a:=a) (i:=i)
    have ve := (iso_grove c inside l).trans iso.2
    have lab := codeAt_ok thin (Emb.trans ve e)
    have big : Hot m V := by unfold Hot; omega
    have uu := undo.lift iso big lab mx
    refine ⟨_,_,ve,step_safe iso (by omega) safe,by rw [grove_mass,value_cons]; omega,rfl,?_,uu⟩
    have len := perm.length_eq
    simp only [List.length_ofFn,List.length_cons] at len
    have code := lab.1 V
    unfold stepTag
    by_cases h : v+w<P+Q
    · have := radix_step h m
      have := radix_base m (v+w)
      split <;> try split
      all_goals omega
    have eq : v+w=P+Q := by omega
    have z : l.length=0 := by split at pay <;> omega
    have f : root V=c := by rw [← roots]; split at toll <;> first | assumption | omega
    rw [if_pos z,if_pos f,← eq]; exact lt

end Tree3.Rose

-- Tree3.Assembly
namespace Tree3.Rose
open Classical T
variable {t n m : Nat} {a : Fin n → T} {b : Fin m → T} {c d z : Colour} {U V W : T}
variable {K L : Nat}
variable {r : Shape} {k s e : Nat} {X : Tree}
variable {l p q : Forest}

def bill (m) := budget m + 2
def labels (m) := 18 * radix m (bill m)
def editCost (m w L) := need m (bill m) L+(L+2)+4*w+3

structure Funds (m k w L : Nat) : Prop where
  pos : 0<w
  many : 2*(labels m*(4*w))<L
  low : 2 ≤ m
  high : m ≤ k
  square : factor m * (k+1) ≤ w*w
  cheap : factor m * editCost m w L ≤ k

variable {h w j : Nat}
theorem Funds.room (f : Funds (128*h) k w L) (cl : ClassAt h k X) (gt : k < X.n) :
    Thin (128*h) X ∧ editCost (128*h) w L ≤ g X := by
  have := f.high
  have t := cl.2.2 (by omega)
  refine ⟨t,?_⟩
  apply Nat.le_of_not_lt; intro small
  have a := linear t
  unfold Tree.total at a
  have v := Nat.le_trans (Nat.mul_le_mul_left (factor (128*h)) (show g X+1 ≤ _ from small)) f.cheap
  omega

noncomputable def readTree (X) := choose (parse X)
theorem read_ok (X) : Real (readTree X) X := choose_spec (parse X)

structure Slip where
  result : T
  num : Nat
  kind : Shape

def Correct (m : Nat) (X : Tree) (j : Nat) (z : Slip) :=
  tree z.result ≼ X ∧ z.num < radix m (bill m) ∧
  (∀ r : Shape, ¬X ≼ r.tree k → ¬tree z.result ≼ r.tree k) ∧
  Undo m z.kind (g X) (readTree X) z.result j z.num

theorem Funds.slip (f : Funds (128*h) k w L) (X : Tree) (j : Nat) :
    ∃ z, ClassAt h k X → k < X.n → j < L → Correct (k:=k) (128*h) X j z := by
  by_cases hyp : ClassAt h k X ∧ k < X.n ∧ j < L
  · obtain ⟨cl,gt,lt⟩ := hyp
    obtain ⟨thin,lg⟩ := f.room cl gt
    have rep := read_ok X
    have e := (realizes _).into rep
    obtain ⟨r,a⟩ := realize X
    have mx : MaxR r (g X) (readTree X) :=
      ⟨(basic_real _ _).sub rep a, fun u =>
        Nat.not_succ_le_self _ (BasicAt.le (X:=X) (n:=g X+1) ⟨r,u.back (basic_real _ _) rep⟩)⟩
    have one : 1<X.n := by have := f.low; have := f.high; omega
    have b : need (128*h) (bill (128*h)) j ≤ need (128*h) (bill (128*h)) L :=
      Nat.mul_le_mul_left _ (by omega)
    unfold editCost at lg
    obtain ⟨V,t,sub,safe,_,_,n,undo⟩ := plan_aux thin e mx (thin_budget thin e)
      (restricted_changes cl.1 one rep) (D:=j+2) (Or.inl rfl)
      (show need (128*h) (bill (128*h)) j+(j+2) ≤ g X by omega)
    refine ⟨⟨V,t,r⟩,fun _ _ _ => ⟨sub.back (realizes _) rep,n,?_,undo⟩⟩
    intro q _ y
    obtain ⟨i,u⟩ := safe q k ((realizes _).sub (basic_real _ _) y)
    rcases q.classify (u.back rep (basic_real _ _)) with fit|ex
    · have z : BasicAt X X.n := ⟨q,q.compare (q.fits _) fit (Nat.le_refl _)⟩
      exact Nat.not_le_of_gt gt (Nat.le_trans z.le cl.2.1)
    have := ex.2.1; omega
  exact ⟨⟨single 0,0,⟨true,0,0,fun _ => rfl⟩⟩,fun a b c => False.elim (hyp ⟨a,b,c⟩)⟩


theorem build_geometry (f : Funds (128*h) k w L) : Nonempty (Geometry h k) := by
  let z := fun X j => choose (f.slip X j)
  have ok : ∀ X j, ClassAt h k X → k < X.n → j < L → Correct (k:=k) (128*h) X j (z X j) :=
    fun X j => choose_spec (f.slip X j)
  let cond := fun X => ClassAt h k X ∧ k < X.n ∧ g X + 2*w ≤ k
  have get : ∀ X, cond X → Nonempty (Bank X w k) := by
    rintro X ⟨a,b,c⟩
    have v := (f.room a b).2; unfold editCost at v
    exact bank f.pos b c (by omega)
  let grow := fun X => if a : cond X then (choice (get X a)).F else fun _ => X
  refine ⟨⟨w,L,labels (128*h),f.pos,f.many,?_,fun X j => tree (z X j).result,
    fun X j => 18*(z X j).num+fam (z X j).kind,?_,?_,grow,?_,?_⟩⟩
  · intro X cl
    by_cases b : k<X.n
    · have a := linear (f.room cl b).1
      have u := Nat.le_trans (Nat.mul_le_mul_left (factor (128*h)) (show g X+1 ≤ k+1 from Nat.succ_le_succ cl.2.1)) f.square
      unfold Tree.total at a; omega
    omega
  · intro X j a b c
    obtain ⟨e,l,s,_⟩ := ok X j a b c
    exact ⟨e,pack_lt l (fam_lt _),s⟩
  · intro X Y j i a b c d e l same tag eq
    have x := (ok X j a c e).2.2.2
    have y := (ok Y i b d l).2.2.2
    obtain ⟨u,v⟩ := pack_eq (fam_lt _) (fam_lt _) tag
    rw [eq,fam_inj v] at x
    obtain ⟨s,eq⟩ := x.recover y ⟨same.1,same.2⟩ u
    exact ⟨⟨s.1.back (read_ok X) (read_ok Y),s.2.back (read_ok Y) (read_ok X)⟩,eq⟩
  · intro X j a b c d
    have p : cond X := ⟨a,b,c⟩
    dsimp only [grow]; rw [dif_pos p]
    exact (choice (get X p)).ok j d
  · intro X j i a b c d e
    have p : cond X := ⟨a,b,c⟩
    dsimp only [grow]; rw [dif_pos p]
    exact (choice (get X p)).inj j i d e

end Tree3.Rose

-- Tree3.Arithmetic
namespace Tree3.Rose
open Coding
variable {x y n h m k a w : Nat}

theorem sq_pow (h : 4 ≤ x) : x*x ≤ 2^x := by
  induction h with
  | refl => decide
  | step h ih =>
    rename_i x; change 4 ≤ x at h
    have q := Nat.mul_le_mul_right x h
    rw [Nat.succ_mul, Nat.mul_succ, Nat.pow_succ]; omega

theorem prod1 (v : 4 ≤ n) (a : x ≤ tower n) (b : y ≤ tower n) :
    x*y ≤ tower (n+1) :=
  Nat.le_trans (Nat.mul_le_mul a b) (sq_pow (Nat.le_trans (by omega) (tower_ge n)))

theorem plus1 (v : 4 ≤ n) (a : x ≤ tower n) (b : y ≤ tower n) :
    x+y ≤ tower (n+1) := by
  have p := prod1 v (show 2 ≤ tower n from Nat.le_trans (by omega) (tower_ge n))
    (Nat.le_refl (tower n))
  omega

theorem power2 (v : 4 ≤ n) (a : x ≤ tower n) (b : y ≤ tower n) :
    x^y ≤ tower (n+2) := by
  calc
    x^y ≤ (2^x)^y := Nat.pow_le_pow_left (Nat.le_of_lt (exponential x)) _
    _ = 2^(x*y) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2^(tower (n+1)) := Nat.pow_le_pow_right (by decide) (prod1 v a b)
    _ = tower (n+2) := rfl

theorem start_height (b : 65 ≤ h) : 10000*h ≤ tower (h-59) := by
  induction b with
  | refl =>
    have q := Nat.pow_le_pow_right (by decide : 0<2) (show 20 ≤ tower 5 from Nat.le_trans (by decide : 20 ≤ tower 4) (tower_mono (by decide)))
    change 10000*65 ≤ tower (5+1)
    rw [tower]
    exact Nat.le_trans (by decide : 10000*65 ≤ 2^20) q
  | step b ih =>
    rename_i h; change 65 ≤ h at b
    rw [show h.succ-59 = (h-59)+1 by omega]
    have := prod1 (by omega : 4 ≤ h-59) (show 2 ≤ tower (h-59) by omega)
      (Nat.le_refl (tower (h-59)))
    omega

structure Bound (m a : Nat) : Prop where
  base : 100 ≤ a
  small : m ≤ a
  fac : factor m ≤ a
  lab : labels m ≤ a
  slope : maxSize m + variety m + 100 + bill m ≤ a

theorem at_scale (v : 4 ≤ n) (lg : 100 ≤ tower n) (l : m ≤ tower n)
    (b : branching m ≤ tower n) (p : bill m ≤ tower n) :
    Bound m (tower (n+15)) := by
  have m1 : maxSize m ≤ tower (n+2) :=
    power2 v b (by unfold branching at b; omega)
  have m2 : B (maxSize m) ≤ tower (n+3) :=
    plus1 (by omega) m1 (liftTower (show 3 ≤ tower n by omega) (by omega))
  have m3 : A (maxSize m) ≤ tower (n+5) :=
    power2 (by omega) m2 (liftTower m1 (by omega))
  have m4 : (A (maxSize m))^(maxSize m) ≤ tower (n+7) :=
    power2 (by omega) m3 (liftTower m1 (by omega))
  have m5 := prod1 (n:=n+7) (by omega) (liftTower m3 (by omega)) m4
  have m6 : variety m ≤ tower (n+9) :=
    prod1 (n:=n+8) (by omega) (liftTower m2 (by omega)) m5
  have c := power2 v lg p
  have d := power2 v lg (show budget m ≤ tower n by unfold bill at p; omega)
  have t := plus1 (by omega : 4 ≤ n+2) m1 (liftTower (show 10 ≤ tower n by omega) (by omega))
  have fac : coef m (budget m) ≤ tower (n+4) :=
    prod1 (n:=n+3) (by omega) (liftTower d (by omega)) t
  have u := plus1 (by omega : 4 ≤ n+9) m6 (liftTower (show 2 ≤ tower n by omega) (by omega))
  have r : radix m (bill m) ≤ tower (n+11) :=
    prod1 (n:=n+10) (by omega) (liftTower c (by omega)) u
  have y := plus1 (n:=n+9) (by omega) (liftTower m1 (by omega)) m6
  have z := plus1 (n:=n+10) (by omega) y (liftTower lg (by omega))
  refine ⟨liftTower lg (by omega),liftTower l (by omega),?_,?_,?_⟩
  · exact liftTower (plus1 (by omega) fac (liftTower (show 3 ≤ tower n by omega) (by omega))) (by omega)
  · exact liftTower (prod1 (n:=n+11) (by omega) (liftTower (show 18 ≤ tower n by omega)
      (by omega)) r) (by omega)
  · exact liftTower (plus1 (n:=n+11) (by omega) z (liftTower p (by omega))) (by omega)

theorem big_scale (hh : 65 ≤ h) (hk : tower (h-35) < k) :
    ∃ a, Bound (128*h) a ∧ a^10 ≤ k := by
  have lg := start_height hh
  have b := at_scale (n:=h-59) (m:=128*h) (by omega) (by omega) (by omega)
    (by unfold branching; omega) (by unfold bill budget; omega)
  have := b.base
  have p := power2 (by omega : 4 ≤ h-59+15) (Nat.le_refl (tower (h-59+15)))
    (show 10 ≤ tower (h-59+15) by omega)
  exact ⟨_,b,Nat.le_trans (liftTower p (by omega : h-59+15+2 ≤ h-35)) (Nat.le_of_lt hk)⟩

end Tree3.Rose

-- Tree3.Edits
namespace Tree3.Rose
variable {m a w k L : Nat}

theorem Bound.cheap (b : Bound m a) (p : 0<w) (u : a^4*w ≤ k) :
    factor m * editCost m w (10*a*w) ≤ k := by
  have big := b.base
  let L := 10*a*w
  have z : w ≤ L := Nat.le_mul_of_pos_left _ (by omega)
  have l : 3 ≤ L := Nat.le_trans (by omega : 3 ≤ 10*a) (Nat.le_mul_of_pos_right _ p)
  have v : need m (bill m) L ≤ a*(2*L) := Nat.mul_le_mul b.slope (by omega)
  have q := Nat.mul_le_mul_right L (show 10 ≤ a by omega)
  have c : editCost m w L ≤ 3*a*L := by
    unfold editCost
    rw [show a*(2*L)=2*(a*L) by ac_rfl] at v
    rw [Nat.mul_assoc]; omega
  calc
    _ ≤ a*(3*a*L) := Nat.mul_le_mul b.fac c
    _ = 30*a^3*w := by
      unfold L
      rw [show (30:Nat) = 3*10 by decide, Nat.pow_succ, Nat.pow_two]; ac_rfl
    _ ≤ a*a^3*w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = a^4*w := by rw [← Nat.pow_succ']
    _ ≤ k := u

theorem Bound.funds (b : Bound m a) (low : 2 ≤ m) (high : a^10 ≤ k) :
    ∃ w L, Funds m k w L := by
  have big := b.base
  have ap : 0<a := by omega
  have p : 0<a^4 := Nat.pow_pos ap
  let w := k / a^4
  have small : a^6 ≤ w :=
    (Nat.le_div_iff_mul_le p).mpr (by rw [← Nat.pow_add]; exact high)
  have pos : 0<w := Nat.lt_of_lt_of_le (Nat.pow_pos ap) small
  have up : k+1 ≤ (w+1)*a^4 :=
    (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self w)
  have a1 : a ≤ a^10 := by
    have t := Nat.pow_le_pow_right ap (by decide : 1 ≤ 10)
    rwa [Nat.pow_one] at t
  refine ⟨w,10*a*w,pos,?_,low,Nat.le_trans b.small (Nat.le_trans a1 high),?_,
    b.cheap pos (Nat.mul_div_le k _)⟩
  · have rearr (x y : Nat) : 2*(x*(4*y))=8*x*y := by rw [show (8:Nat)=2*4 by decide]; ac_rfl
    rw [rearr]
    have := b.lab
    exact Nat.mul_lt_mul_of_pos_right (by omega) pos
  · calc
      _ ≤ a*((2*w)*a^4) := Nat.mul_le_mul b.fac (Nat.le_trans up (Nat.mul_le_mul_right _ (by omega)))
      _ = 2*a^5*w := by rw [Nat.pow_succ a 4]; ac_rfl
      _ ≤ a*a^5*w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = a^6*w := by rw [← Nat.pow_succ']
      _ ≤ w*w := Nat.mul_le_mul_right _ small

theorem edits : EditLemma := by
  intro h k hh hk
  obtain ⟨a,b,c⟩ := big_scale hh hk
  obtain ⟨w,L,f⟩ := b.funds (by omega) c
  exact build_geometry f
end Tree3.Rose

namespace Tree3
theorem longest_length {s N} (h : Longest s N) :
    ∃ M, MaxVertices s N M ∧ N = 2*M-1 :=
  length_reduction Rose.edits.estimates Rose.markers Rose.records h

theorem tree3_odd : ∀ N : Nat, IsTREE3 N → N % 2 = 1 :=
  odd_given_edits Rose.edits

theorem tree3_not_even {N : Nat} (h : IsTREE3 N) : ¬ 2 ∣ N := by
  have := tree3_odd N h; omega
end Tree3

-- Tree3.Minimal
/-! Minimal bad sequences, with a domain predicate for use on forests. -/
namespace Tree3.Well
open Classical
variable {α : Type} {R : α → α → Prop} {P : α → Prop} {f g : Nat → α}

def Bad (R : α → α → Prop) (P : α → Prop) (f : Nat → α) :=
  (∀ i, P (f i)) ∧ ∀ i j, i < j → ¬R (f i) (f j)

def WQ (R : α → α → Prop) (P : α → Prop) :=
  ∀ f, Bad R P f → False

def Agrees (f g : Nat → α) (n : Nat) := ∀ i, i<n → f i = g i

theorem stable {s : Nat → Nat → α} (a : ∀ n, Agrees (s (n+1)) (s n) n)
    {i j : Nat} (h : i<j) : s j i = s (i+1) i := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i=j
    · subst j; rfl
    exact (a j i (by omega)).trans (ih (by omega))

def Minimal (R : α → α → Prop) (P : α → Prop) (wt : α → Nat) (f : Nat → α) :=
  Bad R P f ∧ ∀ n g, Bad R P g → Agrees g f n → wt (f n) ≤ wt (g n)

theorem minimal (wt : α → Nat) (b : Bad R P f) :
    ∃ g, Minimal R P wt g := by
  let S := {u // Bad R P u}
  have step : ∀ n (u : S), ∃ v : S, Agrees v.val u.val n ∧
      ∀ g, Bad R P g → Agrees g u.val n → wt (v.val n) ≤ wt (g n) := by
    intro n u
    let Q := fun k => ∃ g, Bad R P g ∧ Agrees g u.val n ∧ wt (g n)=k
    obtain ⟨k,_,⟨g,b,a,e⟩,low⟩ := first_witness (P:=Q)
      ⟨wt (u.val n),Nat.le_refl _,u.val,u.property,fun _ _ => rfl,rfl⟩
    refine ⟨⟨g,b⟩,a,?_⟩
    intro t h v
    change wt (g n) ≤ _
    rw [e]; exact Nat.le_of_not_lt (fun lt => low _ lt ⟨t,h,v,rfl⟩)
  let seq : Nat → S := Nat.rec ⟨f,b⟩ (fun n u => choose (step n u))
  let s := fun i => (seq i).val
  have a : ∀ n, Agrees (s (n+1)) (s n) n := fun n => (choose_spec (step n (seq n))).1
  let t := fun i => s (i+1) i
  have eq : ∀ i j, i<j → s j i = t i := fun _ _ h => stable a h
  refine ⟨t,⟨fun i => (seq (i+1)).property.1 i,?_⟩,?_⟩
  · intro i j lt
    rw [← eq i (j+1) (by omega),← eq j (j+1) (by omega)]
    exact (seq (j+1)).property.2 i j lt
  · intro n g p e
    exact (choose_spec (step n (seq n))).2 g p (fun i h => (e i h).trans (eq i n h).symm)

/-- A bad sequence of smaller objects could replace a tail, starting at
the least index of an object from which one of them was obtained. -/
theorem smaller_wq {wt : α → Nat} (b : Minimal R P wt f)
    (trans : ∀ {x y z}, R x y → R y z → R x z) :
    WQ R (fun x => P x ∧ ∃ i, R x (f i) ∧ wt x < wt (f i)) := by
  intro g h
  let Q := fun i => ∃ j, R (g j) (f i) ∧ wt (g j) < wt (f i)
  obtain ⟨t,u⟩ := (h.1 0).2
  obtain ⟨n,_,⟨j,_,lt⟩,low⟩ := first_witness (P:=Q) ⟨t,Nat.le_refl _,0,u⟩
  let v := fun k => if k<n then f k else g (j+(k-n))
  have ok : Bad R P v := by
    constructor
    · intro i; unfold v; split
      · exact b.1.1 i
      · exact (h.1 _).1
    intro i k d; unfold v
    split <;> split
    · exact b.1.2 i k d
    · obtain ⟨m,e,w⟩ := (h.1 (j+(k-n))).2
      have z : n ≤ m := Nat.le_of_not_lt (fun l => low m l ⟨_,e,w⟩)
      exact fun a => b.1.2 i m (by omega) (trans a e)
    · omega
    · exact h.2 _ _ (by omega)
  have z := b.2 n v ok (fun _ l => if_pos l)
  simp only [v,Nat.lt_irrefl,if_false,Nat.sub_self,Nat.add_zero] at z
  exact Nat.not_le_of_gt lt z
end Tree3.Well

-- Tree3.Infinite
namespace Tree3.Well
open Classical

def Often (p : Nat → Prop) := ∀ n, ∃ i, n ≤ i ∧ p i
abbrev Pool := {p // Often p}
def all : Pool := ⟨fun _ => True,fun n => ⟨n,Nat.le_refl _,trivial⟩⟩

theorem ahead {f : Nat → Nat} (h : ∀ i, f i < f (i+1)) {i j} (l : i<j) :
    f i < f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i=j
    · subst j; exact h i
    exact Nat.lt_trans (ih (by omega)) (h j)

theorem next (R : Nat → Nat → Prop)
    (good : ∀ f : Nat → Nat, (∀ i j, i<j → f i < f j) → ∃ i j, i<j ∧ R (f i) (f j))
    (p : Pool) : ∃ i, p.val i ∧ Often (fun j => p.val j ∧ i<j ∧ R i j) := by
  apply byContradiction; intro no
  have cut : ∀ i, ∃ n, ∀ j, n ≤ j → p.val i → p.val j → ¬R i j := by
    intro i
    apply byContradiction; intro h
    have q : p.val i := byContradiction (fun u => h ⟨0,fun _ _ a => False.elim (u a)⟩)
    apply no; refine ⟨i,q,?_⟩
    intro n; apply byContradiction; intro u
    exact h ⟨n+i+1,fun j l _ v r => u ⟨j,by omega,v,by omega,r⟩⟩
  have pick : ∀ i, ∃ j, i<j ∧ p.val j ∧ ∀ k, j ≤ k → p.val i → p.val k → ¬R i k := by
    intro i
    obtain ⟨n,t⟩ := cut i
    obtain ⟨j,l,h⟩ := p.property (n+i+1)
    exact ⟨j,by omega,h,fun k v => t k (by omega)⟩
  obtain ⟨i,_,b⟩ := p.property 0
  let f : Nat → Nat := Nat.rec i (fun _ a => choose (pick a))
  have up : ∀ j, f j < f (j+1) := fun j => (choose_spec (pick (f j))).1
  have hit : ∀ j, p.val (f j) := by
    intro j; cases j with
    | zero => exact b
    | succ j => exact (choose_spec (pick (f j))).2.1
  obtain ⟨u,v,l,e⟩ := good f (fun _ _ a => ahead up a)
  have uv : f (u+1) ≤ f v := by
    by_cases a : u+1=v
    · rw [a]; exact Nat.le_refl _
    exact Nat.le_of_lt (ahead up (by omega : u+1<v))
  exact (choose_spec (pick (f u))).2.2 (f v) uv (hit u) (hit v) e

theorem nested {p : Nat → Pool} (s : ∀ i j, (p (i+1)).val j → (p i).val j)
    {i j k} (l : i ≤ j) (h : (p j).val k) : (p i).val k := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih (s _ _ h)

theorem extract (R : Nat → Nat → Prop)
    (good : ∀ f : Nat → Nat, (∀ i j, i<j → f i < f j) → ∃ i j, i<j ∧ R (f i) (f j)) :
    ∃ f : Nat → Nat, ∀ i j, i<j → f i < f j ∧ R (f i) (f j) := by
  let x := fun p => choose (next R good p)
  let step := fun p : Pool => (⟨fun j => p.val j ∧ x p < j ∧ R (x p) j,
    (choose_spec (next R good p)).2⟩ : Pool)
  let s : Nat → Pool := Nat.rec all (fun _ p => step p)
  have sub : ∀ i j, (s (i+1)).val j → (s i).val j := fun _ _ a => a.1
  refine ⟨fun i => x (s i),?_⟩
  intro i j l
  have e : (s (i+1)).val (x (s j)) :=
    nested sub l (choose_spec (next R good (s j))).1
  exact e.2

theorem repeat_value (v : Nat → Nat) {m : Nat} (bd : ∀ i, v i < m) :
    ∃ i j, i<j ∧ v i = v j := by
  apply byContradiction; intro no
  have t := pigeon (m:=m+1) v (fun i _ => bd i) (by
    intro i j _ _ e
    by_cases a : i<j
    · exact False.elim (no ⟨i,j,a,e⟩)
    by_cases b : j<i
    · exact False.elim (no ⟨j,i,b,e.symm⟩)
    omega)
  omega
end Tree3.Well

-- Tree3.Kruskal
namespace Tree3.Rose
open Classical T Well

def InSet (P : T → Prop) (l : Forest) := ∀ U ∈ l, P U

theorem match_nil (l : Forest) : Mat [] l := by
  induction l with
  | nil => exact Mat.refl _
  | cons U _ ih => exact Mat.skip U ih

theorem pair_of_wq {α : Type} {R : α → α → Prop} {P : α → Prop} (w : WQ R P)
    {f : Nat → α} (h : ∀ i, P (f i)) : ∃ i j, i<j ∧ R (f i) (f j) :=
  byContradiction (fun no => w f ⟨h,fun i j l e => no ⟨i,j,l,e⟩⟩)

/-- Higman's argument for lists, with the unordered matching relation. -/
theorem forests_wq {P} (w : WQ Sub P) : WQ Mat (InSet P) := by
  intro g bad
  obtain ⟨f,b⟩ := minimal List.length bad
  have tails := smaller_wq b (fun p q => Mat.trans p q)
  have non : ∀ i, ∃ A : T × Forest, f i=A.1::A.2 := by
    intro i
    cases e : f i with
    | nil =>
      exact False.elim (b.1.2 i (i+1) (by omega) (by rw [e]; exact match_nil _))
    | cons U l => exact ⟨(U,l),rfl⟩
  let u := fun i => (choose (non i)).1
  let l := fun i => (choose (non i)).2
  have eq : ∀ i, f i=u i::l i := fun i => choose_spec (non i)
  have ok : ∀ i, InSet P (u i::l i) := fun i => eq i ▸ b.1.1 i
  obtain ⟨v,hv⟩ := extract (fun i j => u i ⊑ₜ u j) (by
    intro z _
    exact pair_of_wq w (f:=fun i => u (z i)) (fun _ => ok _ _ List.mem_cons_self))
  apply tails (fun i => l (v i))
  constructor
  · intro i
    refine ⟨fun U h => ok _ U (List.mem_cons_of_mem _ h),v i,?_⟩
    rw [eq]
    exact ⟨Mat.skip _ (Mat.refl _),by simp⟩
  intro i j lt e
  obtain ⟨a,h⟩ := hv i j lt
  apply b.1.2 _ _ a
  rw [eq,eq (v j)]
  exact Mat.push h e

/-- Kruskal for three labels and non-plane finite rooted trees. -/
theorem kruskal : WQ Sub (fun _ => True) := by
  intro g bad
  obtain ⟨f,b⟩ := minimal mass bad
  have sub := smaller_wq b (fun p q => Sub.trans p q)
  have fs := forests_wq sub
  have rep : ∀ i, ∃ l, f i = grove (root (f i)) l := by
    intro i; cases f i with
    | bud c a => exact ⟨_,(as_bud c a).symm⟩
  let l := fun i => choose (rep i)
  have eq : ∀ i, f i=grove (root (f i)) (l i) := fun i => choose_spec (rep i)
  obtain ⟨v,hv⟩ := extract (fun i j => root (f i) = root (f j)) (by
    intro z _
    obtain ⟨i,j,d,e⟩ := repeat_value (fun i => (root (f (z i))).val)
      (fun i => (root (f (z i))).isLt)
    exact ⟨i,j,d,Fin.ext e⟩)
  apply fs (fun i => l (v i))
  constructor
  · intro i U h
    obtain ⟨k,rfl⟩ := List.get_of_mem h
    refine ⟨trivial,v i,?_⟩
    rw [eq (v i)]
    exact ⟨child _ _ k,smaller _ _ k⟩
  intro i j d e
  obtain ⟨a,h⟩ := hv i j d
  apply b.1.2 _ _ a
  rw [eq (v i),eq (v j)]
  exact link h e

theorem trees_wq (s : Seq) : ∃ i j, i<j ∧ s i ≼ s j := by
  obtain ⟨i,j,d,e⟩ := pair_of_wq kruskal (f:=fun i => readTree (s i)) (fun _ => trivial)
  exact ⟨i,j,d,e.back (read_ok _) (read_ok _)⟩
end Tree3.Rose

-- Tree3.Existence
namespace Tree3
open Classical Well Coding

/-- The size restriction allows finitely many codes at a fixed position.
If all finite lengths were possible, thinning the family one coordinate
at a time would produce an infinite bad sequence. -/
theorem bounded_lengths : ∃ B, ∀ s n, Good s n → n ≤ B := by
  apply byContradiction; intro no
  have long : ∀ m, ∃ s, Good s m := by
    intro m
    apply byContradiction; intro h
    apply no; refine ⟨m,?_⟩
    intro s n g
    exact Nat.le_of_not_lt (fun l => h ⟨s,g.cut (Nat.le_of_lt l)⟩)
  let s := fun m => choose (long m)
  have ok : ∀ m, Good (s m) m := fun m => choose_spec (long m)
  have step : ∀ i (p : Pool), ∃ k, p.val k ∧ i<k ∧
      Often (fun j => p.val j ∧ i<j ∧ s j i ≼ s k i) := by
    intro i p
    let v := fun j => if i<j then code (i+1) (s j i) else limit (i+1)
    have bd : ∀ j, v j < limit (i+1)+1 := by
      intro j; unfold v; split
      · rename_i h
        exact Nat.lt_succ_of_lt (code_lt (Nat.lt_succ_of_le ((ok j).bound i h)))
      · omega
    let t : Pool := ⟨fun j => p.val j ∧ i<j,by
      intro n
      obtain ⟨j,a,b⟩ := p.property (n+i+1)
      exact ⟨j,by omega,b,by omega⟩⟩
    obtain ⟨k,⟨h,l⟩,freq⟩ := Well.next (fun a b => v a=v b)
      (fun f _ => repeat_value (fun j => v (f j)) (fun _ => bd _)) t
    refine ⟨k,h,l,?_⟩
    intro n
    obtain ⟨j,a,⟨b,d⟩,_,e⟩ := freq n
    simp only [v,if_pos l,if_pos d] at e
    exact ⟨j,a,b,d,code_emb (Nat.lt_succ_of_le ((ok j).bound i d))
      (Nat.lt_succ_of_le ((ok k).bound i l)) e.symm⟩
  let pick := fun i p => choose (step i p)
  let thin := fun i (p : Pool) => (⟨fun j => p.val j ∧ i<j ∧ s j i ≼ s (pick i p) i,
    (choose_spec (step i p)).2.2⟩ : Pool)
  let q : Nat → Pool := Nat.rec Well.all thin
  let k := fun i => pick i (q i)
  have sub : ∀ i j, (q (i+1)).val j → (q i).val j := fun _ _ a => a.1
  obtain ⟨i,j,d,e⟩ := Rose.trees_wq (fun i => s (k i) i)
  have a : (q (i+1)).val (k j) := nested sub d (choose_spec (step j (q j))).1
  have l : j<k j := (choose_spec (step j (q j))).2.1
  exact (ok (k j)).bad i j d l (Emb.trans a.2.2 e)

theorem tree3_exists : ∃ N, IsTREE3 N := by
  obtain ⟨B,h⟩ := bounded_lengths
  obtain ⟨N,_,⟨s,g⟩,max⟩ := largest (P:=fun n => ∃ s, Good s n)
    ⟨4,h _ _ demo_ok,demo,demo_ok⟩
  exact ⟨N,s,g,fun u m a => max m (h u m a) ⟨u,a⟩⟩

noncomputable def TREE3 : Nat := choose tree3_exists
theorem TREE3_spec : IsTREE3 TREE3 := choose_spec tree3_exists
theorem TREE3_unique {n} (h : IsTREE3 n) : n = TREE3 := unique h TREE3_spec
theorem TREE3_odd : TREE3 % 2 = 1 := tree3_odd _ TREE3_spec
theorem TREE3_not_even : ¬ 2 ∣ TREE3 := tree3_not_even TREE3_spec
end Tree3

-- Audit
open Tree3
#check @parity_reduction
#print ParityGoal
#print GeometryLemma
#print MarkerLemma
#print RecordLemma
#print axioms parity_reduction
#print axioms length_reduction
#print axioms even_obstruction
#print axioms Longest.subtree
#print axioms peak_exists
#print axioms Shape.exception_count
#print axioms Shape.no_exceptions
#print axioms Shape.classify
#print axioms Mixed.capacity_lower
#print axioms Grid.huge
#print axioms Mixed.sparse_impossible
#print axioms dense_impossible

#print axioms tall
#print axioms thin_at_scale
#print axioms scale
#print axioms Mixed.sparse_bound
#check @huge_peak
#print axioms huge_peak
#print axioms rich_lower
#print EditLemma
#check @parity_from_edits
#print axioms parity_from_edits
#check @parity_criterion
#check @odd_of_largest_monochrome_basic
#check @even_majority
#print axioms parity_criterion
#print axioms largest_basic
#print axioms odd_of_largest_monochrome_basic
#print axioms even_majority

#check Rose.markers
#check Rose.records
#check @no_mixed
#check @odd_if_no_exceptions
#check odd_given_edits
#print axioms Rose.markers
#print axioms Rose.records
#print axioms no_mixed
#print axioms odd_if_no_exceptions
#print axioms odd_given_edits

#check Rose.edits
#print axioms Rose.edits
#check @longest_length
#print axioms longest_length
#check tree3_odd
#print axioms tree3_odd
#check Rose.kruskal
#print axioms Rose.kruskal
#check tree3_exists
#print axioms tree3_exists
#print Tree3.TREE3
#check TREE3_spec
#check @TREE3_unique
#print axioms TREE3_spec
#print axioms TREE3_unique
#check TREE3_odd
#print axioms TREE3_odd
#check TREE3_not_even
#print axioms TREE3_not_even

-- Statement
/-!
An explicit statement using the one-based convention. The only data type
reused from the main development in the statement is Tree3.Tree.
-/
namespace OneBased

def FitsIn (A B : Tree3.Tree) : Prop :=
  ∃ f : Nat → Nat,
    (∀ x, x ≤ A.n → f x ≤ B.n) ∧
    (∀ x y, x ≤ A.n → y ≤ A.n → f x = f y → x = y) ∧
    (∀ x, x ≤ A.n → B.col (f x) = A.col x) ∧
    (∀ x y, x ≤ A.n → y ≤ A.n → B.meet (f x) (f y) = f (A.meet x y))

def Attainable (N : Nat) : Prop :=
  ∃ t : Nat → Tree3.Tree,
    (∀ i, 1 ≤ i → i ≤ N → (t i).n + 1 ≤ i) ∧
    ∀ i j, 1 ≤ i → i < j → j ≤ N → ¬ FitsIn (t i) (t j)

theorem agrees (N) : Attainable N ↔ ∃ s, Tree3.Good s N := by
  constructor
  · rintro ⟨t,b,h⟩
    exact ⟨fun i => t (i+1),fun i l => Nat.le_of_succ_le_succ (b (i+1) (by omega) l),
      fun i j d l => h (i+1) (j+1) (by omega) (by omega) l⟩
  rintro ⟨s,g⟩
  refine ⟨fun i => s (i-1),?_,?_⟩
  · intro i a b; have := g.bound (i-1) (by omega); dsimp; omega
  · intro i j a d l
    exact g.bad (i-1) (j-1) (by omega) (by omega)

theorem maximum_is_odd :
    ∃ N : Nat, Attainable N ∧ (∀ n, Attainable n → n ≤ N) ∧ N % 2 = 1 := by
  obtain ⟨N,s,g,b⟩ := Tree3.tree3_exists
  refine ⟨N,(agrees N).mpr ⟨s,g⟩,?_,Tree3.tree3_odd N ⟨s,g,b⟩⟩
  intro n h
  obtain ⟨t,f⟩ := (agrees n).mp h
  exact b t n f

#check maximum_is_odd
#print axioms maximum_is_odd
end OneBased
