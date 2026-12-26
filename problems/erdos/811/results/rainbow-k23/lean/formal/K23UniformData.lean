import K23WedgeRepresentatives
import EightEndpointData

namespace K23.UniformEndpoint
open Wedge Triangle Trace EightEndpoint

def intercept (w : Six.Row) : Int :=
  Six.D*(mass (pack w)+w[20]!-2*w[21]!)-squares w-5500000*Six.D

def slope (w : Six.Row) : Int := Six.D*(w[18]!+w[19]!)

def good (d : Branch) (i : Cols) (w : Six.Row) : Bool :=
  decide (w.size = 58 ∧ 0 ≤ w[18]! ∧ 0 ≤ w[19]! ∧ 0 ≤ w[20]! ∧ 0 ≤ w[21]! ∧
    2*w[20]! ≤ 5*Six.D ∧ 0 ≤ envelopeH w i) &&
  dual (d.1,[i]) (pack w) (envelopeU w) (envelopeV w) (envelopeW w) (envelopeH w i) &&
  decide (1525000*Six.D ≤ intercept w ∧
    1800000*Six.D ≤ 2*intercept w-slope w ∧
    600000*Six.D ≤ 4*intercept w-3*slope w)

def check (d : Branch) := d.2.all fun i => envelopeRows.any (good d i)

theorem checked : representatives.all check = true := by native_decide

end K23.UniformEndpoint
