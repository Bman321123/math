import TwelveFinal
import TwelveResidual
import K23LowWeights

namespace K23.DegreeTwelve

theorem residual_bound : ResidualBound := by
  intro f hf avoid
  exact low_score_bound hf (by decide) avoid residualCount (residualCap : Int) (by decide)
    (fun k => (residual_range k).2) residual_zero (fun _ _ _ ha hb hc h => residual_arithmetic ha hb hc h)

theorem degree_twelve (f : Coloring) (hf : Balanced 73 12 f) : Rainbow f :=
  degree_twelve_of residual_bound f hf

end K23.DegreeTwelve
