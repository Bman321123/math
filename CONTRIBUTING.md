# Adding research

## Repository layout

A problem may have several independently reviewable results. The problem page tracks the scope of each one and explains which questions remain open.

~~~text
problems/<collection>/<problem>/
  README.md
  results/<result>/
    README.md
    paper/
    lean/
~~~

A collection can be a numbered catalogue such as `erdos` or a topic for unnumbered problems. A result may also include supporting computations and data. Build instructions live alongside the result.

## Adding a problem or result

1. Choose a stable path under `problems/<collection>/<problem>/`. Use catalogue numbers when available and lowercase hyphenated names otherwise.
2. Start the problem page from [the problem template](templates/problem.md). State the original question and link its source. Keep a separate row for each result.
3. Give each theorem, counterexample or substantial partial result its own `results/<slug>/` directory and [result page](templates/result.md). List the precise hypotheses, conclusion, exceptions and relationship to prior work.
4. Include the manuscript source and matching PDF in `paper/` when available. Keep the Lean project in `lean/`, with a pinned toolchain and all certificate inputs. For other methods, document how to reproduce them from a fresh checkout.
5. Update the root index. Check links, run the documented commands and report the verification evidence in the pull request. Keep generated caches, private working notes and credentials out of commits.

## Status conventions

Track the original problem separately from its individual results. A proof of a special case leaves the general question open unless the implication is established.

- **Conjecture** records a precise statement without a proof.
- **Draft** means a proposed argument is available for review.
- **Lean verified** means the stated theorem builds in the supplied environment. Document any extra assumptions, external computations and trusted compiler features.
- **Published** links to the publication. Record preprints and peer review separately.

Describe mathematical sources and AI assistance. Include an explicit comparison with earlier statements whenever claiming an improvement.
