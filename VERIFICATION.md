# Local verification record

The source files below were checked with the official Linux x86-64 build of
Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).

| Check | Local result |
| --- | --- |
| Lake build | Both modules compiled. The two statement stubs are intentional. |
| Axiom audit | Both targets use only `propext`, `Classical.choice`, `Quot.sound`. |
| Lake Comparator | Both target statements matched. The Lean kernel accepted their proofs. |
| Additional replay of the exports | Lean paranoid, lean4lean, NanoDa, con-leche and con-ron all accepted. |
| Metadata | Validated against the formalization.yaml v0.4 JSON schema. |

The local environment could not mount the tmpfs required by bubblewrap.
Consequently the local Comparator run used its no-sandbox option. The
additional checkers ran on explicit exports from the built modules. This
limits the assurance of the local checks. Use the default sandbox on a
suitable Linux host for independent reproduction. No Palomar submission,
registry review, or expert peer review is claimed here.

## SHA-256 of checked inputs

```text
8d0b513a254dfae8d2bb1c8056341405fdcb1f8b83e1a6fdfd271fc18bfa9836  Audit.lean
8dfee198eeacc651ec989162e9f65b685b5f252f7c1c9c1d76521200dabf0b14  Challenge.lean
f57185e43493feda656a1516de93293f78e09b607717251891a7e1617abdb859  Solution.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean-toolchain
282a7d1fc7a56f565650b22c19556f33638ebaf0fdd2532f83fb63b0e9ddc388  lakefile.toml
65b4db1e6ba4aac6abdb828e6ceab5bb712d948733a68363e993bc683e86cb4f  lake-manifest.json
542d2179d8ba5b65f5372807e5b2b8ab0f6e8f4e7de62d2c22accc55f3655fd3  comparator.json
2bad2c9c869f54dedb4f2518d00c78f94ed8df63b27b66e1fecadf66d34ec561  formalization.yaml
5ce36ba13c851d9b7797a79197edefe7cff67df02c7f00849c01ffc7bedf2dff  LICENSE
```
