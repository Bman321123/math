# Checking the sharp threshold

Run these commands in this directory with Lean 4.19.0 and Lake. The pinned toolchain is selected automatically by elan. Allow time for the finite computations on the first build.

~~~sh
lake build
lake env lean Audit.lean
~~~

The audit prints `K23.sharp_threshold : K23.SharpThreshold` and its dependencies. The expected axioms are `propext`, `Classical.choice`, `Lean.ofReduceBool` and `Quot.sound`. The native computations rely on the Lean compiler through `Lean.ofReduceBool`. There should be no `sorryAx`.

## Reading the proof

- [K23](formal/K23.lean) gives the definitions.
- [Rainbow](formal/Rainbow.lean) assembles the lower and upper bounds. Follow its imports to the proofs for the individual small degrees.
- [K23Midrange](formal/K23Midrange.lean) covers even degrees from 20 to 40.
- [K23GridFinal](formal/K23GridFinal.lean) handles all remaining degrees from 42 onwards.

The [certificates](certificates/) are input data embedded by the proof. After editing them, run `lake clean` before rebuilding and auditing. The separate [Python check](../paper/check.py) reproduces numerical bounds in the paper and is optional for the Lean build.
