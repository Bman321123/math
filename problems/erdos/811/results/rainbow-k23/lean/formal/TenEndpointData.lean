import K23WedgeRepresentatives
import EightEndpointData

namespace K23.TenEndpoint
open Wedge Triangle Trace EightEndpoint

def rawRows := Six.parse (include_str "../certificates/k23_ten_weights.txt")
def penaltyAt (w : Int) : Int :=
  ((List.range 11).map Int.ofNat).foldl (fun m i => max m (i*w-i*i*Six.D)) 0
def penalty (w : Six.Row) := pairs palette (fun a b => penaltyAt (dotMatrix w a b))
def rawMatrix (w : Six.Row) : Wedge.Matrix :=
  fun a b => dotMatrix w a b + diag (37500000-w[21]!) a b

def rawGood (d : Branch) (i : Cols) (j target : Int) (w : Six.Row) : Bool :=
  decide (w.size = 58 ∧ 0 ≤ w[19]! ∧ 0 ≤ w[20]! ∧ 0 ≤ w[21]!) &&
  dual (d.1,[i]) (pack w) (rawU w) (rawV w) (rawMatrix w) (rawH w i) &&
  decide (581*Six.D+100*target ≤
    10*mass (pack w)+w[18]!+10*w[21]!-j*(w[19]!+w[20]!)-penalty w)

def raw (d : Branch) (j target : Int) :=
  1 ≤ j && j ≤ 5 && d.2.all (fun i => rawRows.any (rawGood d i j target))

def envelopeGood (d : Branch) (i : Cols) (j target : Int) (w : Six.Row) : Bool :=
  decide (w.size = 58 ∧ 0 ≤ w[18]! ∧ 0 ≤ w[19]! ∧ 0 ≤ w[20]! ∧ 0 ≤ w[21]! ∧
    2*w[20]! ≤ 5*Six.D) &&
  dual (d.1,[i]) (pack w) (envelopeU w) (envelopeV w) (envelopeW w) (envelopeH w i) &&
  decide (10*Six.D*target ≤
    10*Six.D*(mass (pack w)+w[20]!-2*w[21]!)-10*squares w-55*Six.D*Six.D +
      Six.D*(envelopeH w i-j*(w[18]!+w[19]!)))

def envelope (d : Branch) (j target : Int) : Bool :=
  d.2.all fun i => envelopeRows.any (envelopeGood d i j target)

def targets : List (Int × Int) :=
  [(1,1750000),(2,1429000),(3,1264000),(4,1134000),(5,949000),(6,720000),(7,450000),(8,250000)]

def check (d : Branch) := targets.all fun (j,p) => envelope d j p || raw d j p

private theorem checked : representatives.all check = true := by native_decide

theorem certified_orbit {n t : Nat} {f : Fin n → Fin n → Colour}
    (hf : Balanced n t f) {x y z} {d : Branch} (hd : d ∈ branches) (rd : realized f x y z d) :
    ∃ (p : Colour → Colour) (swap : Bool) (e : Branch),
      inj p ∧ onto p ∧
      realized (recolour f p) x (if swap then z else y) (if swap then y else z) e ∧
      check e = true :=
  certify_on_representatives check checked hf hd rd

end K23.TenEndpoint
