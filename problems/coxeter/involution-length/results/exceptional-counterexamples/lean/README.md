# Checking the $H_3$ counterexample in Lean 4

Run this command in this directory with Lean 4.37.1 (selected automatically by `elan` via [`lean-toolchain`](lean-toolchain)). The file is completely standalone: it requires no Lake project, no Mathlib, and no external dependencies.

~~~sh
lean HartRowleyH3.lean
~~~

Compilation completes in approximately 14 seconds with exit status 0 and prints the axiom audit for every main theorem. Every finite check is evaluated directly by the Lean 4 kernel via `decide`: there is zero `sorry`, zero `admit`, zero custom `axiom`, zero `unsafe`/`partial`, and zero `native_decide` (`Lean.ofReduceBool`).

The expected axioms are:
- `HartRowleyH3.h3_coxeter_relations`: no axioms.
- `HartRowleyH3.H3Coxeter.h3_power_relations`: `propext`, `Quot.sound`.
- All remaining theorems (`h3_presentation_equiv`, `h3_exact_length`, `h3_has_ancestor_property`, `h3_ancestor_decomp_unique`, `h3_conj_1_3_counterexample`, `h3_conj_1_3_disproved`, `h3_conj_1_3_all_counterexamples`, `h3_suffix_ilen_mismatch`): `propext`, `Classical.choice`, `Quot.sound`.

## Reading the proof

[`HartRowleyH3.lean`](HartRowleyH3.lean) (2,692 lines) is organized into seven sections:
1. Exact arithmetic in $\mathbb{Z}[\varphi]$ ($\varphi^2 = \varphi + 1$) and $3\times 3$ matrices proving the exact Coxeter orders of $H_3$.
2. Utility lemmas for linear kernel checks.
3. The 120-element table for $H_3$ (matrices, right-multiplication table, canonical reduced words, lengths, inverses, involution list, and lexicographically sorted distinctness index).
4. The abstract Coxeter group `H3Coxeter := Quot H3Rel`, its group isomorphism `H3Coxeter ≃ Fin 120` via a 396-step braid-rewrite certificate (`transCert`) covering all 360 right multiplications, and exactness of minimal Coxeter length (`h3_exact_length`).
5. Verbatim Hart & Rowley definitions (`isPrefix`, `isInvolution`, `isIPref`, `isAncestor`, `hasAncestorProperty`, `isAncestorDecomp`).
6. Kernel proof of the ancestor property on all 119 non-identity elements and uniqueness of ancestor decompositions.
7. Main disproof theorems: `h3_conj_1_3_counterexample`, `h3_conj_1_3_disproved`, `h3_conj_1_3_all_counterexamples` (classifying elements `55, 57, 68`), and `h3_suffix_ilen_mismatch`.
