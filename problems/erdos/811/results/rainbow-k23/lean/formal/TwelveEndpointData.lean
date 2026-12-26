import K23WedgeRepresentatives
import EightEndpointData

namespace K23.TwelveEndpoint
open Wedge Triangle Trace EightEndpoint

def envelopeGood (d : Branch) (i : Cols) (j target : Int) (w : Six.Row) : Bool :=
  decide (w.size = 58 ∧ 0 ≤ w[18]! ∧ 0 ≤ w[19]! ∧ 0 ≤ w[20]! ∧ 0 ≤ w[21]! ∧
    2*w[20]! ≤ 5*Six.D) &&
  dual (d.1,[i]) (pack w) (envelopeU w) (envelopeV w) (envelopeW w) (envelopeH w i) &&
  decide (12*Six.D*target ≤
    12*Six.D*(mass (pack w)+w[20]!-2*w[21]!)-12*squares w-66*Six.D*Six.D +
      Six.D*(envelopeH w i-j*(w[18]!+w[19]!)))

def envelope (d : Branch) (j target : Int) : Bool :=
  d.2.all fun i => envelopeRows.any (envelopeGood d i j target)

def targets : List (Int × Int) :=
  [(1,1500000),(2,1457000),(3,1281000),(4,1142000),(5,1017000),(6,903000),(7,796000),(8,537000),(9,336000)]

def check (d : Branch) := targets.all fun (j,p) => envelope d j p

private theorem checked : representatives.all check = true := by native_decide

theorem certified_orbit {n t : Nat} {f : Fin n → Fin n → Colour}
    (hf : Balanced n t f) {x y z} {d : Branch} (hd : d ∈ branches) (rd : realized f x y z d) :
    ∃ (p : Colour → Colour) (swap : Bool) (e : Branch),
      inj p ∧ onto p ∧
      realized (recolour f p) x (if swap then z else y) (if swap then y else z) e ∧
      check e = true :=
  certify_on_representatives check checked hf hd rd

end K23.TwelveEndpoint
