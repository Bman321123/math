import FourteenFinal
import FourteenResidual
import K23LowWeights

namespace K23.DegreeFourteen

theorem residual_bound : ResidualBound := by
  intro f hf avoid
  exact low_score_bound hf (by decide) avoid residualCount (residualCap : Int) (by decide)
    (fun k => (residual_range k).2) residual_zero (fun _ _ _ ha hb hc h => residual_arithmetic ha hb hc h)

theorem degree_fourteen (f : Coloring) (hf : Balanced 85 14 f) : Rainbow f :=
  degree_fourteen_of residual_bound f hf

end K23.DegreeFourteen
