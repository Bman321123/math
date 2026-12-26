import K23OrderedTriples
import TenBlocks
import TenNorm
import TenPrices
import K23Local

namespace K23.DegreeTen
open Helly
abbrev Table := Colour → Colour → Nat
def quiet (M : Table) (k j : Nat) :=
  decide (∀ i l, k + DegreeSix.skew (M i l) (M l i) < 10-j)

def tableSpecial (M : Table) (k : Nat) :=
  decide (k ≤ 4) && quiet M k 1 &&
    decide (∀ i j l : Colour, i ≠ j → Cut.side 7 i = Cut.side 7 j →
      Cut.side 7 i ≠ Cut.side 7 l → M i j + M l l < 9)

def tableSpecialPay (M : Table) (k : Nat) : Int := if tableSpecial M k then 1000000 else 0

def residualCount (k : Nat) : Int :=
  ([0,11548000,10651230,11559760,11560000,10710000,9600000,7875000,5600000,3975000] : List Int )[k]?.getD 0

def residual (f : Coloring) (x y : V) := residualCount (count f x y)

def fits (M : Table) (k j : Nat) (t : Tri) :=
  decide (∀ i l, 10 + M l i ≤ k + j + M i l → arc t i l = true)

def rate (M : Table) (k j : Nat) :=
  if j < k then 0 else if quiet M k j then 200 else
  match DegreeSix.triples.find? (fits M k j) with
  | none => 0
  | some (a,b,c) => min 100 (13 * min (M a b) (min (M b c) (M c a)))

def legal (M : Table) (k j w : Nat) :=
  decide (w ≤ 200 ∧ (0 < w → k ≤ j) ∧ (100 < w → quiet M k j = true)) &&
  (w == 0 || quiet M k j || DegreeSix.triples.any fun t =>
    fits M k j t && decide (∀ i l, arc t i l = true → w ≤ 13*M i l))

def value (M : Table) (c : Colour) : Int :=
  let A : Trace.Matrix := fun i j => ↑(M i j)
  12500000 + 100000*(Trace.gain A - 2*(Trace.tr A - A c c)) + 6400000*(10-Trace.tr A)

def cyclePayment (a b c : Nat) : Int := 10*(1529*(a:Int)+2308*(b:Int)+1539*(c:Int))

def inspectPair (M : Table) (k a b c : Nat) :=
  legal M k 2 a && legal M k 3 b && legal M k 4 c &&
    decide (∀ d, value M d + (if 6 ≤ k then (gain k : Int) - value M d else 0) ≤
      basePrice k + residualCount k + cyclePayment a b c + tableSpecialPay M k ∧
      (6 ≤ k → value M d ≤ (gain k : Int)))

def testPair (M : Table) :=
  let k := sumSix (fun i => M i i)
  if 0 < k ∧ k ≤ 9 then
    let a := rate M k 2
    let b := rate M k 3
    let c := rate M k 4
    inspectPair M k a b c && inspectPair (fun i j => M j i) k a b c
  else true

theorem block_trace (u v : Quad) :
    sumSix (fun i => blockPair u v i i) = u.trace + v.trace := by
  change u.a + (u.d + ((u.a + u.b + u.c + u.d - 10) +
    (v.a + (v.d + ((v.a + v.b + v.c + v.d - 10) + 0))))) = _
  unfold Quad.trace
  omega

def canonical (u : Quad) := decide (u.block 0 0 ≤ u.block 1 1 ∧
  u.block 1 1 ≤ u.block 2 2 ∧ (u.block 1 1 = u.block 2 2 → u.block 0 1 ≤ u.block 0 2))

def lowQuads := quads.filter (fun u => u.trace ≤ 9 && canonical u)

def LocalTable : Prop :=
    (lowQuads.all fun u => lowQuads.all fun v => testPair (blockPair u v)) = true

end K23.DegreeTen
