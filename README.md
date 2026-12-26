# Mathematics

Research on open problems, organized by problem and individual result. Each result has a stable directory for its statement, manuscript, proof and verification instructions.

## Results

| Problem | Result | Status | Materials |
| --- | --- | --- | --- |
| [Erdős 811](problems/erdos/811/) | [Sharp threshold for rainbow $K_{2,3}$](problems/erdos/811/results/rainbow-k23/) | Lean verified · manuscript draft | [PDF](problems/erdos/811/results/rainbow-k23/paper/main.pdf) · [Theorem](problems/erdos/811/results/rainbow-k23/lean/formal/Rainbow.lean) |

## Organization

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

[Adding a problem or result](CONTRIBUTING.md) · [Problem template](templates/problem.md) · [Result template](templates/result.md)
