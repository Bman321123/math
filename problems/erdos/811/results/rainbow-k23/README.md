# The sharp threshold for rainbow $K_{2,3}$ in balanced six-colourings

**Max Friedman** · [Erdős 811](../../) · Manuscript draft · Lean verified

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean theorem](lean/formal/Rainbow.lean) · [Verification guide](lean/)

## Theorem

Every balanced six-colouring of $K_{6t+1}$ with $t\ge 6$ contains a rainbow $K_{2,3}$. Each vertex has exactly $t$ incident edges of every colour. The affine plane of order five gives an avoiding colouring at $t=4$. Each colour class is regular on an odd number of vertices, so $t$ must be even. The first forced order above the obstruction is **37**.

## Context

[6l5uar](https://github.com/6l5uar/erdos-811/blob/ded387a96ee321762f722434760ebe228e4675a5/lean/Erdos811/K23m6.lean#L690-L694) proved unrestricted forcing for $t\ge1048$. [QingCaiA](https://github.com/QingCaiA/balanced-six/blob/84d805573034fd261ff286a731ce52a16e60ae95/PAPER.md#L10-L20) obtained the sharp cutoff with an additional neighbourhood condition. The theorem here allows arbitrary balanced six-colourings, including the 521 even degrees from 6 through 1046.

The manuscript uses two-pole comparison matrices, weighted counts of paths and cliques, and simultaneous bounds on directed colour transitions. For $t\ge42$, five levels of agreement suffice to handle the entire infinite range. Earlier work and extensive assistance from OpenAI Codex are described in the manuscript.

## Reproduce

From this directory, use Lean 4.19.0 with Lake and Tectonic 0.17 for the paper. The optional arithmetic check uses Python 3.10 or later with only the standard library.

~~~sh
cd lean
lake build
lake env lean Audit.lean
cd ../paper
tectonic main.tex
python -B -S check.py
~~~

The PDF is included for reading without a TeX installation. Tectonic may download TeX resources on its first run. Native finite checks trust the Lean compiler. The formal result and the manuscript have separate review status.
