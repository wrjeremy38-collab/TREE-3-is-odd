# On the Parity of TREE(3)

*A structural approach to the parity of Harvey Friedman's TREE function, formalized in Lean 4.*

## Overview

TREE(3) is one of the most famously large finite integers arising naturally in mathematics. Despite its precise combinatorial definition, even elementary arithmetic properties of TREE(3) have remained remarkably difficult to determine.

This project presents a computer-verified proof that

$$
\boxed{\mathrm{TREE}(3) \equiv 1 \pmod{2}}
$$

The proof establishes this result without computing TREE(3) or approximating its numerical value. Instead, it investigates the structural properties of extremal sequences of finite labeled rooted trees.

## Main Theorem

Let $T_1, \ldots, T_N$ be any longest admissible sequence in the definition of TREE(3), and let

$$
M = \max_{1 \leq i \leq N} |T_i|.
$$

Then

$$
\boxed{N = 2M - 1.}
$$

In particular, **TREE(3) is odd.**

This identity establishes a precise relationship between the maximum length of an admissible sequence and the maximum number of vertices occurring in that sequence.

## Definition of TREE(n)

Consider a finite sequence of nonempty rooted trees $T_1, \ldots, T_N$ whose vertices are labeled from a set of $n$ colors, subject to the following conditions.

- Each tree $T_i$ contains at most $i$ vertices.
- For every $i < j$, there exists no label-preserving and infimum-preserving embedding of $T_i$ into $T_j$.

The maximum possible length of such a sequence is denoted by $\mathrm{TREE}(n)$.

The existence of this maximum follows from Kruskal's tree theorem together with a finite branching argument.

## Proof Strategy

The proof combines techniques from extremal combinatorics, well-quasi-order theory, structural tree analysis, and combinatorial encoding.

### 1. Existence and Finiteness

Establish the existence and uniqueness of the maximum admissible sequence length through a formalization of Kruskal's tree theorem for three labels.

### 2. Structural Decomposition

Identify extremal families of monochromatic paths and uniformly leaf-labeled stars.

Derive the counting identity

$$
N = 2k + 1 + \delta + E,
$$

where

- $k+1$ is the maximum size of an embeddable basic tree.
- $\delta$ indicates whether the extremal basic tree is a mixed-color star.
- $E$ counts exceptional terms in the terminal block.

### 3. Elimination of Exceptions

Construct reversible subtree reductions and apply double-counting arguments to exclude exceptional configurations.

This establishes

$$
E = 0.
$$

### 4. Exclusion of Mixed-Color Extremal Stars

Develop structural encodings that transform hypothetical mixed-color extremal configurations into strictly longer admissible sequences, contradicting maximality.

This establishes

$$
\delta = 0.
$$

### 5. Derivation of the Parity Theorem

Combining the structural results yields

$$
N = 2k + 1 = 2M - 1,
$$

and consequently

$$
\mathrm{TREE}(3) \equiv 1 \pmod{2}.
$$

## Further Structural Results

The same framework establishes several additional properties of every longest admissible sequence.

### Midpoint Theorem

The largest tree occurs uniquely at the midpoint of the sequence.

$$
|T_M| = M
$$

### Terminal Structure Theorem

The final $M$ trees form a monochromatic family of paths or stars with strictly decreasing vertex counts.

$$
|T_{M+j}| = M-j, \qquad 0 \leq j < M.
$$

### Predecessor Theorem

The tree immediately preceding the midpoint has exactly one or three vertices.

$$
|T_{M-1}| \in \{1,3\}.
$$

### Prefix Size Bound

Every tree preceding the midpoint satisfies

$$
|T_i| \leq \min(i,M-i+2), \qquad i<M.
$$

In particular,

$$
|T_i| \leq \left\lfloor\frac{M+2}{2}\right\rfloor.
$$

### Continuation Enumeration Theorem

Once the first $M-1$ terms of a longest admissible sequence are fixed, there are exactly

$$
\boxed{2^M}
$$

admissible continuations, including the empty continuation, up to termwise mutual embedding.

Exactly one of these continuations achieves maximum length.

These results reveal a remarkably rigid structure underlying an extraordinarily large combinatorial quantity.

## Formal Verification

The proof is implemented in Lean 4 using only its standard library.

| Property | Status |
|---|---|
| Lean version | 4.19.0 |
| External mathematical dependencies | None |
| Parity formalization | 8,845 lines |
| Extended structural formalization | 9,419 lines |
| `sorry` declarations | 0 |
| Additional axioms | 0 |
| Compilation errors | 0 |

The principal formalized theorems are

```lean
theorem TREE3_odd : TREE3 % 2 = 1 :=
  tree3_odd _ TREE3_spec

theorem TREE3_not_even : ¬ 2 ∣ TREE3 :=
  tree3_not_even TREE3_spec
```

### Axiom Dependencies

The final theorem depends only on the standard Lean axioms.

```lean
#print axioms Tree3.TREE3_odd
```

Expected output:

```text
'Tree3.TREE3_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

No additional mathematical axioms or unproved lemmas are introduced.

## Reproducing the Verification

### Requirements

- Lean 4.19.0
- Lake

### Build the Project

```bash
lake build
```

### Verify the Main Results

```bash
lake env lean Audit.lean
lake env lean Statement.lean
```

### Verify the Extended Structural Results

```bash
lake env lean Midpoint.lean
```

### Standalone Verification

Alternatively, the consolidated proof can be verified directly.

```bash
lean TREE3-Midpoint.lean
```

## Research Status

The Lean formalization has successfully passed kernel verification.

Independent mathematical review of the correspondence between the formal definitions and Friedman's original formulation, as well as a comprehensive assessment of prior work, remains desirable.

No claim of historical priority is made at this stage.

The question of whether TREE(3) is prime or composite remains unresolved by this work.

## Open Questions

- Does the identity $N=2M-1$ hold for $\mathrm{TREE}(n)$ for every positive integer $n$?
- Is $\mathrm{TREE}(n)$ always odd?
- Do longest admissible sequences exhibit a recursive hierarchy of extremal blocks?
- Can the structural techniques developed here determine additional arithmetic properties of TREE(3)?
- Can similar methods be applied to other combinatorial functions of extreme growth?

## References

- Harvey Friedman, [FOM 273: Sigma01/optimal/size](https://fomarchive.ugent.be/2006-March/010279.html), 2006.
- Joseph B. Kruskal, *Well-Quasi-Ordering, The Tree Theorem, and Vazsonyi's Conjecture*, Transactions of the American Mathematical Society, 1960.
- [Parity of TREE(3)?](https://math.stackexchange.com/questions/1450249/parity-of-tree3), Mathematics Stack Exchange, 2015.
- [Is any property of the number TREE(3) known?](https://math.stackexchange.com/questions/2067861/is-any-property-of-the-number-tree3-known), Mathematics Stack Exchange, 2016.

---

*An integer may be far beyond the reach of explicit computation while still possessing an accessible and remarkably rigid mathematical structure.*
