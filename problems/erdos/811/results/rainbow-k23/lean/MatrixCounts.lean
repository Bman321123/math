import EightLocal
import TenLocal
import TwelveLocal
import FourteenLocal
import K23FiniteTables

/-! Reproduce the size comparison in formal/README.md.
Run with lake env lean MatrixCounts.lean after lake build.
The counts exclude pairs that immediately return true on trace alone. -/
namespace K23

private def eligible (bound : Nat) (traces : List Nat) : Nat :=
  let histogram := (List.range bound).map fun k => (k,traces.count k)
  (histogram.map fun (i,a) => (histogram.map fun (j,b) =>
    if 0 < i+j ∧ i+j < bound then a*b else 0).sum).sum

private def sizes (t bound : Nat) (actual : List Nat) : Nat × Nat × Nat :=
  let before := (TripleBlocks.quads t).map TripleBlocks.Quad.trace
  (t, eligible (if t ≤ 14 then t else t/2) before, eligible bound actual)

#eval sizes 8 8 (DegreeEight.lowQuads.map DegreeEight.Quad.trace)
#eval sizes 10 10 (DegreeTen.lowQuads.map DegreeTen.Quad.trace)
#eval sizes 12 12 (DegreeTwelve.lowQuads.map DegreeTwelve.Quad.trace)
#eval sizes 14 7 (DegreeFourteen.lowQuads.map DegreeFourteen.Quad.trace)
#eval sizes 16 8 ((GeneralCycles.lowQuads 16).map TripleBlocks.Quad.trace)
#eval sizes 18 9 ((GeneralCycles.lowQuads 18).map TripleBlocks.Quad.trace)

end K23
