# The diameter of $U(8, \mathbb{Z}/2\mathbb{Z})$ is $34$, refuting the metacyclic-group conjecture

**Benjamin Friedman** · [Unitriangular diameter](../../) · Manuscript draft · Dual C BFS + partial Lean 4.37.1 verification

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean formalization](lean/CayleyPyU8Check.lean) · [Verification guide](lean/)

## Statement

With respect to the fundamental root transvections $T_i = I + E_{i,i+1}$ ($0 \le i \le n-2$) over $\mathbb{F}_2$, the diameter of $U(8, \mathbb{Z}/2\mathbb{Z})$ is **34**, whereas the number of metacyclic groups of order $2^8$ is $\mathrm{A136184}(8) = 37$. This refutes Conjecture 9 of Chervov et al. ([arXiv:2509.19162v2](https://arxiv.org/abs/2509.19162v2), 2025) by a gap of $3$ (in addition to the boundary mismatch $1 \ne 2$ at $n=2$).

Across all $2^{28} = 268{,}435{,}456$ elements, the exact mean distance is $424{,}306{,}289 / 16{,}777{,}216 \approx 25.290626$, the layer sizes peak at $d=27$ ($a_{27} = 39{,}608{,}146$), and there are exactly $3$ antipodes $A_0, A_1, A_2$ at distance $34$. Each antipode is an involution containing $E_{0,7}$ and $E_{1,6}$, with anti-transpose symmetry $A_0 \leftrightarrow A_2$ and $A_1$ fixed.

We also prove an exact closed-form last-column coset distance formula $d_L(v) = 2(n-1-f(v)) - \operatorname{wt}(v)$ on $U(n-1)_L \backslash U(n,\mathbb{Z}/2\mathbb{Z})$, giving coset diameter $2n-3$ and the general inductive upper bound $\operatorname{diam}(U(N, \mathbb{Z}/2\mathbb{Z})) \le (N-1)^2$ for all $N \ge 1$.

## Relationship to earlier work

Conjecture 9 was stated in Chervov et al., *CayleyPy Growth* ([arXiv:2509.19162v2](https://arxiv.org/abs/2509.19162v2), lines 2229–2231), citing [OEIS A136184](https://oeis.org/A136184) (related to [OEIS A007982](https://oeis.org/A007982) and Liedahl's 1996 classification of metacyclic $p$-groups). For $n=3,4,5,6,7$, the exact diameters $4,8,12,19,26$ match $\mathrm{A136184}(n)$. Before claiming strict priority publicly, inspect the revision history of [oeis.org/A136184](https://oeis.org/A136184) and the linked Kaggle notebook `alexandervc/growth-ut5-6-7-8-etc-analysis` directly.

AI coding and reasoning assistants were used extensively in conjecture screening, C BFS auditing, verification, Lean 4 formalization, and manuscript drafting, as disclosed in the paper.

## Materials

- [paper/main.pdf](paper/main.pdf) — formatted 34-page PDF (11-page paper + full verbatim Lean 4 Appendix A).
- [paper/main.tex](paper/main.tex) — LaTeX source with dual-panel vector TikZ/pgfplots figure.
- [paper/check.py](paper/check.py) — stdlib-only Python 3.10+ checker verifying all 3 length-34 words, matrix encodings, involutions, anti-transpose symmetries, $\mathrm{A136184}(1..9)$, exact 35-layer sum and mean, and $d_L(v)$ exhaustively for $n=2..12$.
- [paper/audit_u8_full.c](paper/audit_u8_full.c) — dual independent full bitset BFS passes over all $2^{28}$ states (column-major right mult and row-major left mult).
- [lean/CayleyPyU8Check.lean](lean/CayleyPyU8Check.lean) — standalone Lean 4.37.1 verification file (1,538 lines, 92 theorems, zero Mathlib, zero `sorry`, zero `native_decide`).

## Verification

```sh
cd paper
python3 -B -S check.py
gcc -O3 audit_u8_full.c -o audit_u8_full && ./audit_u8_full
cd ../lean
lean CayleyPyU8Check.lean
cd ../paper
tectonic main.tex
```

**Scope note:** Both C BFS runs agree on every layer count $a_0, \dots, a_{34}$ (`FULL_PROFILE_MATCH=YES`, 2.63 s and 2.95 s). Lean 4.37.1 kernel-verifies the algebraic definitions, all three length-34 antipode certificates and their symmetries, the general coset distance theorem, and the $(N-1)^2$ upper bound using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), but does **not** re-run the $2^{28}$-state BFS inside the Lean kernel.
