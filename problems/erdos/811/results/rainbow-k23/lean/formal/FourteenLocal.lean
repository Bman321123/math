import K23OrderedTriples
import FourteenBlocks
import FourteenNorm
import FourteenPrices
import K23Local

namespace K23.DegreeFourteen
open Helly
abbrev Table := Colour → Colour → Nat
def quiet (M : Table) (k j : Nat) :=
  decide (∀ i l, k + DegreeSix.skew (M i l) (M l i) < 14-j)

def residualCount (k : Nat) : Int :=
  ([0,27503480,21709740,27502680,27220460,27334720,27503200,24325000,19644000,17857000,15240000,11793000,11240000,5545000] : List Int )[k]?.getD 0

def residual (f : Coloring) (x y : V) := residualCount (count f x y)

def fits (M : Table) (k j : Nat) (t : Tri) :=
  decide (∀ i l, 14 + M l i ≤ k + j + M i l → arc t i l = true)

def rate (M : Table) (k j : Nat) :=
  if j < k then 0 else if quiet M k j then 392 else
  match DegreeSix.triples.find? (fits M k j) with
  | none => 0
  | some (a,b,c) => min 196 (18 * min (M a b) (min (M b c) (M c a)))

def legal (M : Table) (k j w : Nat) :=
  decide (w ≤ 392 ∧ (0 < w → k ≤ j) ∧ (196 < w → quiet M k j = true)) &&
  (w == 0 || quiet M k j || DegreeSix.triples.any fun t =>
    fits M k j t && decide (∀ i l, arc t i l = true → w ≤ 18*M i l))

def value (M : Table) (c : Colour) : Int :=
  let A : Trace.Matrix := fun i j => ↑(M i j)
  24500000 + 100000*(Trace.gain A - 2*(Trace.tr A - A c c)) + 8970000*(14-Trace.tr A)

def cyclePayment (a b c d e : Nat) : Int := 10*(2814*(a:Int)+937*(b:Int)+1557*(c:Int)+1962*(d:Int)+75*(e:Int))

def inspectPair (M : Table) (k a b c e g : Nat) :=
  legal M k 2 a && legal M k 3 b && legal M k 4 c && legal M k 5 e && legal M k 6 g &&
    decide (∀ d, value M d + (if 7 ≤ k then (gain k : Int) - value M d else 0) ≤
      basePrice k + residualCount k + cyclePayment a b c e g ∧
      (7 ≤ k → value M d ≤ (gain k : Int)))

def testPair (M : Table) :=
  let k := sumSix (fun i => M i i)
  if 0 < k ∧ k ≤ 6 then
    let a := rate M k 2
    let b := rate M k 3
    let c := rate M k 4
    let e := rate M k 5
    let g := rate M k 6
    inspectPair M k a b c e g && inspectPair (fun i j => M j i) k a b c e g
  else true

theorem block_trace (u v : Quad) :
    sumSix (fun i => blockPair u v i i) = u.trace + v.trace := by
  change u.a + (u.d + ((u.a + u.b + u.c + u.d - 14) +
    (v.a + (v.d + ((v.a + v.b + v.c + v.d - 14) + 0))))) = _
  unfold Quad.trace
  omega

def canonical (u : Quad) := decide (u.block 0 0 ≤ u.block 1 1 ∧
  u.block 1 1 ≤ u.block 2 2 ∧ (u.block 1 1 = u.block 2 2 → u.block 0 1 ≤ u.block 0 2))

def lowQuads := quads.filter (fun u => u.trace ≤ 6 && canonical u)

def LocalTable : Prop :=
    (lowQuads.all fun u => lowQuads.all fun v => testPair (blockPair u v)) = true

end K23.DegreeFourteen
