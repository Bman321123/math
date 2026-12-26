import K23WedgeRepresentatives
import EightEndpointData

namespace K23.FourteenEndpoint
open Wedge Triangle Trace EightEndpoint

def envelopeGood (d : Branch) (i : Cols) (j target : Int) (w : Six.Row) : Bool :=
  decide (w.size = 58 ∧ 0 ≤ w[18]! ∧ 0 ≤ w[19]! ∧ 0 ≤ w[20]! ∧ 0 ≤ w[21]! ∧
    2*w[20]! ≤ 5*Six.D) &&
  dual (d.1,[i]) (pack w) (envelopeU w) (envelopeV w) (envelopeW w) (envelopeH w i) &&
  decide (14*Six.D*target ≤
    14*Six.D*(mass (pack w)+w[20]!-2*w[21]!)-14*squares w-77*Six.D*Six.D +
      Six.D*(envelopeH w i-j*(w[18]!+w[19]!)))

def envelope (d : Branch) (j target : Int) : Bool :=
  d.2.all fun i => envelopeRows.any (envelopeGood d i j target)

def targets : List (Int × Int) :=
  [(1,1500000),(2,1490000),(3,1320000),(4,1207000),(5,1095000),(6,993000),
   (7,900000),(8,810000),(9,580000),(10,400000),(11,270000)]

def check (d : Branch) := targets.all fun (j,p) => envelope d j p

private theorem checked : representatives.all check = true := by native_decide

theorem certified_orbit {n t : Nat} {f : Fin n → Fin n → Colour}
    (hf : Balanced n t f) {x y z} {d : Branch} (hd : d ∈ branches) (rd : realized f x y z d) :
    ∃ (p : Colour → Colour) (swap : Bool) (e : Branch),
      inj p ∧ onto p ∧
      realized (recolour f p) x (if swap then z else y) (if swap then y else z) e ∧
      check e = true :=
  certify_on_representatives check checked hf hd rd

end K23.FourteenEndpoint
