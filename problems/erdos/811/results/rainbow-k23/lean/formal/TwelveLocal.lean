import K23OrderedTriples
import TwelveBlocks
import TwelveNorm
import TwelvePrices
import K23Local

namespace K23.DegreeTwelve
open Helly
abbrev Table := Colour → Colour → Nat
def quiet (M : Table) (k j : Nat) :=
  decide (∀ i l, k + DegreeSix.skew (M i l) (M l i) < 12-j)

def tableMarkPay (M : Table) (k : Nat) : Int :=
  if k ≤ 5 then 931680 + (if quiet M k 6 then 3602496 else 0) else 0

def residualCount (k : Nat) : Int :=
  ([0,18900020,18900800,17536320,18903520,18901280,17656800,13712600,12107200,9816600,9620000,4735000] : List Int )[k]?.getD 0

def residual (f : Coloring) (x y : V) := residualCount (count f x y)

def fits (M : Table) (k j : Nat) (t : Tri) :=
  decide (∀ i l, 12 + M l i ≤ k + j + M i l → arc t i l = true)

def rate (M : Table) (k j : Nat) :=
  if j < k then 0 else if quiet M k j then 288 else
  match DegreeSix.triples.find? (fits M k j) with
  | none => 0
  | some (a,b,c) => min 144 (15 * min (M a b) (min (M b c) (M c a)))

def legal (M : Table) (k j w : Nat) :=
  decide (w ≤ 288 ∧ (0 < w → k ≤ j) ∧ (144 < w → quiet M k j = true)) &&
  (w == 0 || quiet M k j || DegreeSix.triples.any fun t =>
    fits M k j t && decide (∀ i l, arc t i l = true → w ≤ 15*M i l))

def value (M : Table) (c : Colour) : Int :=
  let A : Trace.Matrix := fun i j => ↑(M i j)
  18000000 + 100000*(Trace.gain A - 2*(Trace.tr A - A c c)) + 7660000*(12-Trace.tr A)

def cyclePayment (a b c d : Nat) : Int := 10*(1246*(a:Int)+1584*(b:Int)+2131*(c:Int)+223*(d:Int))

def inspectPair (M : Table) (k a b c e : Nat) :=
  legal M k 1 a && legal M k 3 b && legal M k 4 c && legal M k 5 e &&
    decide (∀ d, value M d + (if 6 ≤ k then (gain k : Int) - value M d else 0) ≤
      basePrice k + residualCount k + cyclePayment a b c e + tableMarkPay M k ∧
      (6 ≤ k → value M d ≤ (gain k : Int)))

def testPair (M : Table) :=
  let k := sumSix (fun i => M i i)
  if 0 < k ∧ k ≤ 11 then
    let a := rate M k 1
    let b := rate M k 3
    let c := rate M k 4
    let e := rate M k 5
    inspectPair M k a b c e && inspectPair (fun i j => M j i) k a b c e
  else true

theorem block_trace (u v : Quad) :
    sumSix (fun i => blockPair u v i i) = u.trace + v.trace := by
  change u.a + (u.d + ((u.a + u.b + u.c + u.d - 12) +
    (v.a + (v.d + ((v.a + v.b + v.c + v.d - 12) + 0))))) = _
  unfold Quad.trace
  omega

def canonical (u : Quad) := decide (u.block 0 0 ≤ u.block 1 1 ∧
  u.block 1 1 ≤ u.block 2 2 ∧ (u.block 1 1 = u.block 2 2 → u.block 0 1 ≤ u.block 0 2))

def lowQuads := quads.filter (fun u => u.trace ≤ 11 && canonical u)

def LocalTable : Prop :=
    (lowQuads.all fun u => lowQuads.all fun v => testPair (blockPair u v)) = true

end K23.DegreeTwelve
