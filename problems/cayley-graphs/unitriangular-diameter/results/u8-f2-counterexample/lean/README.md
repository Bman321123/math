# Checking the Lean 4 formalization

Run the standalone file in this directory with Lean 4.37.1 (no Mathlib or `lakefile` is required). The pinned toolchain in [lean-toolchain](lean-toolchain) is selected automatically by elan.

```sh
lean CayleyPyU8Check.lean
```

To inspect the axiom dependencies of the main theorems, append `#print axioms` commands via stdin:

```sh
(cat CayleyPyU8Check.lean; cat <<'EOF'
#print axioms CayleyPyU8.evalWord_word0
#print axioms CayleyPyU8.evalWord_word1
#print axioms CayleyPyU8.evalWord_word2
#print axioms CayleyPyU8.A0_involution
#print axioms CayleyPyU8.A1_involution
#print axioms CayleyPyU8.A2_involution
#print axioms CayleyPyU8.antiTranspose_A0
#print axioms CayleyPyU8.antiTranspose_A1
#print axioms CayleyPyU8.antiTranspose_A2
#print axioms CayleyPyU8.cosetDist_lower_bound
#print axioms CayleyPyU8.cosetDist_upper_bound
#print axioms CayleyPyU8.cosetDist_e0_tight
#print axioms CayleyPyU8.diam_upper_bound_sq
#print axioms CayleyPyU8.U8_inductive_upper_bound
#print axioms CayleyPyU8.A136184_at_8
#print axioms CayleyPyU8.disproof_gap_at_8
EOF
) | lean --stdin
```

Expected output uses only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` (and no axioms for `A136184_at_8` and `disproof_gap_at_8`). There is no `sorry`, `admit`, custom `axiom`, `unsafe`, `partial`, or `native_decide`.

## Scope

[CayleyPyU8Check.lean](CayleyPyU8Check.lean) (1,538 lines, 92 `theorem` declarations) kernel-verifies:

- General $\mathbb{F}_2$ matrix algebra and upper unitriangular group properties for all $n$.
- All three length-$34$ shortest words evaluating to the antipodes $A_0, A_1, A_2 \in U(8, \mathbb{Z}/2\mathbb{Z})$, their pairwise distinctness, involution property, and anti-transpose symmetries ($A_0 \leftrightarrow A_2$, $A_1$ fixed).
- The exact last-column coset distance formula $d_L(v) = 2(m - f(v)) - \operatorname{wt}(v)$ on $U(m)_L \backslash U(m+1)$ for all $m$, and the inductive upper bound $\operatorname{diam}(U(N, \mathbb{Z}/2\mathbb{Z})) \le (N-1)^2$ for all $N \ge 1$ ($\le 49$ at $N=8$).
- The arithmetic check `A136184_hasler 8 = 37` and `34 ≠ 37`.

It does **not** re-run the exhaustive $2^{28}$-state BFS inside the Lean kernel; global exhaustiveness establishing $\operatorname{diam}(U(8, \mathbb{Z}/2\mathbb{Z})) = 34$ resides in the two independent C BFS runs in [../paper/audit_u8_full.c](../paper/audit_u8_full.c).
