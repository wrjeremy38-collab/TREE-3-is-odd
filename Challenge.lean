module

public import Std

@[expose] public section

/-!
# Parity of TREE(3)

The two statements below use one-based positions. No assumption of finiteness
of the set of attainable lengths is needed. The maximum is proved to exist.
-/

namespace Tree3

/-- The three labels are distinguished by equality. -/
abbrev Colour := Fin 3

/-- Vertices are exactly 0 through n. The root is 0. The relation
x ≤ᵀ y means meet x y = x. The ancestors of each vertex form a chain.
The field below enforces an ancestor-first numbering. Values of the
functions on arguments outside the vertex set play no role. -/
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

end Tree3

namespace OneBased

/-- An injection preserving labels and lowest common ancestors.
The root may map to a non-root vertex. -/
def FitsIn (A B : Tree3.Tree) : Prop :=
  ∃ f : Nat → Nat,
    (∀ x, x ≤ A.n → f x ≤ B.n) ∧
    (∀ x y, x ≤ A.n → y ≤ A.n → f x = f y → x = y) ∧
    (∀ x, x ≤ A.n → B.col (f x) = A.col x) ∧
    (∀ x y, x ≤ A.n → y ≤ A.n → B.meet (f x) (f y) = f (A.meet x y))

/-- A length N is attainable when the first N positions, numbered 1 to N,
meet the size bounds and no earlier tree embeds in a later tree. -/
def Attainable (N : Nat) : Prop :=
  ∃ t : Nat → Tree3.Tree,
    (∀ i, 1 ≤ i → i ≤ N → (t i).n + 1 ≤ i) ∧
    ∀ i j, 1 ≤ i → i < j → j ≤ N → ¬ FitsIn (t i) (t j)

/-- TREE(3) exists and is odd. -/
theorem maximum_is_odd :
    ∃ N : Nat, Attainable N ∧ (∀ n, Attainable n → n ≤ N) ∧ N % 2 = 1 := by
  sorry

/-- Every longest sequence has a largest vertex count M and length 2M − 1. -/
theorem longest_size (t : Nat → Tree3.Tree) (N : Nat)
    (size : ∀ i, 1 ≤ i → i ≤ N → (t i).n + 1 ≤ i)
    (bad : ∀ i j, 1 ≤ i → i < j → j ≤ N → ¬ FitsIn (t i) (t j))
    (best : ∀ n, Attainable n → n ≤ N) :
    ∃ M : Nat, (∀ i, 1 ≤ i → i ≤ N → (t i).n + 1 ≤ M) ∧
      (∃ i, 1 ≤ i ∧ i ≤ N ∧ (t i).n + 1 = M) ∧ N = 2 * M - 1 := by
  sorry

end OneBased
