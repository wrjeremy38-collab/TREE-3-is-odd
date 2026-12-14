# The parity of TREE(3)

**TREE(3) is odd.** In fact, if a longest admissible sequence has length
$N$ and its largest tree has $M$ vertices, then $N = 2M - 1$. Thus every
maximizing sequence has the same largest vertex count, $(N+1)/2$.
The proof does not need a numerical evaluation of $N$.

## The two results

Give each vertex of a finite nonempty rooted tree one of three labels. A
sequence $T_1,\ldots,T_N$ is admissible if $|T_i|\leq i$ and, for every
$i<j$, no injection from $T_i$ to $T_j$ preserves both labels and all
pairwise lowest common ancestors. The injection may take the root to any
vertex. TREE(3) is the greatest attainable length under these rules.

[Challenge.lean](Challenge.lean) gives the whole statement in one page of
Lean definitions and theorem signatures. Its two targets are:

| Declaration | Mathematical content |
| --- | --- |
| `OneBased.maximum_is_odd` | Some attainable length $N$ dominates every attainable length and satisfies $N\bmod 2=1$. This includes existence. |
| `OneBased.longest_size` | For every maximizing sequence, some $M$ bounds all its tree sizes, occurs as a tree size, and satisfies $N=2M-1$. |

[Solution.lean](Solution.lean) proves both results from Lean's standard
library. The project makes no claim about primality or historical priority.

## Reading the definitions

- **Trees.** A `Tree3.Tree` with field `n` has vertices $0,\ldots,n$, so its
  size is $n+1$. Functions are total on natural numbers, but only their values
  on this finite domain enter the definitions. The labels are `Fin 3`.
- **Order and meet.** Define $x\preceq y$ by $\operatorname{meet}(x,y)=x$.
  The meet laws give a partial order with the stated greatest lower bounds.
  The root is its least element. Each vertex's ancestors form a chain, so
  each non-root vertex has a unique greatest strict ancestor, its parent.
  Conversely, number an ordinary rooted tree with the root first and parents
  before children. Its lowest common ancestor operation satisfies these
  fields, including the numerical bound `below`. This correspondence is
  explained here informally.
- **Embeddings.** `OneBased.FitsIn` explicitly requires a map into the target
  vertex set, injectivity on the source vertices, label equality and meet
  preservation. There is no requirement to preserve the numbering.
- **Indices.** `OneBased.Attainable` constrains a sequence only at positions
  1 through $N$. The internal proof uses positions 0 through $N-1$.
  `OneBased.agrees` proves the equivalence by shifting indices.

## How the proof works

The key is to count the end of a longest sequence. Work with zero-based
indices in the next three paragraphs.

1. **Choose a largest basic shape.** Consider monochromatic paths and
   stars whose leaves all have the same label. Choose a largest such shape
   that embeds in any term and write its size as $k+1$. By maximality,
   the term at index $k$ is equivalent to that shape under mutual embedding
   (`Tree3.Shape.at_peak`).
2. **Count the suffix.** Among terms from index $k$ onward, exactly
   $k+1+\delta$ embed into the chosen shape. Here $\delta=1$ when a star's
   centre and leaves have different labels, and $0$ otherwise. In the
   mixed case the two different singleton labels give an extra possibility.
   If $E$ terms in the suffix fail to embed, then
   $N=2k+1+\delta+E$ (`Tree3.Shape.exception_count`).
3. **Remove both possible corrections.** Reversible edits supply local
   bounds on the number of exceptional terms. Counting the same terms in
   size ranges forces $E=0$ (`Tree3.Rose.edits`, `Tree3.Shape.no_exceptions`).
   A mixed star would contradict maximality in either of two cases, handled
   by the marker and record encodings (`Tree3.exclude_mixed`). Thus
   $\delta=0$. The prefix obeys the size bound and the suffix embeds into
   the chosen shape, so $M=k+1$. This gives $N=2M-1$
   (`Tree3.longest_length`).

Existence has a separate proof. `Tree3.Rose.kruskal` establishes the
well-quasi-ordering used here. Finite encodings at each bounded position
and a thinning argument turn arbitrarily long admissible sequences into a
contradiction. See `Tree3.bounded_lengths` and `Tree3.tree3_exists`.

## Reproducing the checks

Use Lean **4.35.0** with Lake. There are no external Lake dependencies.
Run these commands from the project root:

```sh
lake build
lake env lean Audit.lean
lake comparator
```

The first two commands check the Lean files and print axiom dependencies.
Only the two independent statement stubs in `Challenge.lean` generate
intentional `sorry` warnings. The solution imports no challenge code. Each
target uses only `propext`, `Classical.choice` and `Quot.sound`.

Comparator requires Linux with a working bubblewrap setup. For all bundled
checkers run `lake comparator --paranoid`. See [the local verification
record](VERIFICATION.md) for what was actually run during preparation.

## Provenance and scope

The [earlier Lean 4.19.0 proof](https://github.com/wrjeremy38-collab/TREE-3-is-odd/blob/56568c5c233bab3cafffba83722f9987aefd050d/TREE3-Odd.lean)
is part of this project. This revision ports the development to the module
system, updates proof scripts, and gives the size identity a one-based
interface. The maintainer directed the research. AI assistance included
finding proof arguments, writing Lean code, porting it, and preparing this
documentation. [formalization.yaml](formalization.yaml) records the roles
and sources. Independent human review of the mathematical interpretation
remains welcome.

- Harvey Friedman, [FOM 273, Sigma01/optimal/size](https://fomarchive.ugent.be/2006-March/010279.html)
  (2006), paragraph defining TREE[k].
- [Parity of TREE(3)?](https://math.stackexchange.com/questions/1450249/parity-of-tree3),
  Mathematics Stack Exchange (2015).
- Joseph B. Kruskal, *Well-quasi-ordering, the Tree Theorem, and Vazsonyi's
  conjecture*, Transactions of the American Mathematical Society 95 (1960), 210–225.

[MIT license](LICENSE)
