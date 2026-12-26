import K23OrderedTriples
import EightLocalBlocks
import EightNorm
import EightPrices

namespace K23.DegreeEight
open Helly
def residualCount (k : Nat) : Int :=
  ([0,5576000,4830000,5576000,4928000,4855000,2724000,3175000] : List Int )[k]?.getD 0

def residual (f : Coloring) (x y : V) := residualCount (count f x y)

def fits (M : Table) (k j : Nat) (t : Tri) :=
  decide (∀ i l, 8 + M l i ≤ k + j + M i l → arc t i l = true)

def rate (M : Table) (k j : Nat) :=
  if j < k then 0 else if quiet M k j then 64 else
  match DegreeSix.triples.find? (fits M k j) with
  | none => 0
  | some (a,b,c) => min 32 (5 * min (M a b) (min (M b c) (M c a)))

def legal (M : Table) (k j w : Nat) :=
  decide (w ≤ 64 ∧ (0 < w → k ≤ j) ∧ (32 < w → quiet M k j = true)) &&
  (w == 0 || quiet M k j || DegreeSix.triples.any fun t =>
    fits M k j t && decide (∀ i l, arc t i l = true → w ≤ 5*M i l))

def value (M : Table) (c : Colour) : Int :=
  let A : Trace.Matrix := fun i j => ↑(M i j)
  8000000 + 100000*(Trace.gain A - 2*(Trace.tr A - A c c)) + 5100000*(8-Trace.tr A)

def cyclePayment (a b c : Nat) : Int := 20*(506*(a:Int)+3294*(b:Int)+2000*(c:Int))

def inspectPair (M : Table) (k a b c : Nat) :=
  legal M k 1 a && legal M k 2 b && legal M k 3 c &&
    decide (∀ d, value M d + (if 6 ≤ k then (gain k : Int) - value M d else 0) ≤
      price M k + residualCount k + cyclePayment a b c ∧
      (6 ≤ k → value M d ≤ (gain k : Int)))

def testPair (M : Table) :=
  let k := sumSix (fun i => M i i)
  if 0 < k ∧ k ≤ 7 then
    let a := rate M k 1
    let b := rate M k 2
    let c := rate M k 3
    inspectPair M k a b c && inspectPair (fun i j => M j i) k a b c
  else true

theorem block_trace (u v : Quad) :
    sumSix (fun i => blockPair u v i i) = u.trace + v.trace := by
  change u.a + (u.d + ((u.a + u.b + u.c + u.d - 8) +
    (v.a + (v.d + ((v.a + v.b + v.c + v.d - 8) + 0))))) = _
  unfold Quad.trace
  omega

def canonical (u : Quad) := decide (u.block 0 0 ≤ u.block 1 1 ∧
  u.block 1 1 ≤ u.block 2 2 ∧ (u.block 1 1 = u.block 2 2 → u.block 0 1 ≤ u.block 0 2))

def lowQuads := quads.filter (fun u => u.trace ≤ 7 && canonical u)

def LocalTable : Prop :=
    (lowQuads.all fun u => lowQuads.all fun v => testPair (blockPair u v)) = true

end K23.DegreeEight
