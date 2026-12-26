import K23Final
import K23Blocks
import K23Norm

namespace K23.DegreeSix
open Helly

abbrev Table := Colour → Colour → Nat
def cheap (M : Table) (b : Nat) := decide (∀ i j, i ≠ j → M i j ≤ b)
def fee (M : Table) (k : Nat) : Int :=
  if k = 1 then 7290000 else
  if k = 2 then (if cheap M 5 then 7164000 else 4699980) else
  if k = 3 then (if cheap M 4 then 7164000 else 4099968) else
  if k = 4 then 3299976 else if k = 5 then 1620000 else 0

def quiet (M : Table) (k j : Nat) :=
  decide (∀ i l, k + skew (M i l) (M l i) < 6-j)

def bonus (M : Table) (k j : Nat) : Int :=
  if k ≤ j then 8 + (if quiet M k j then 29 else 0) else 0

def triples : List Tri := [(0,1,2),(0,2,1),(3,4,5),(3,5,4)]
def fits (M : Table) (k j : Nat) (t : Tri) :=
  decide (∀ i l, 6 + M l i ≤ k + j + M i l → arc t i l = true)

def rate (M : Table) (k j : Nat) :=
  if j < k then 0 else if quiet M k j then 18 else
  match triples.find? (fits M k j) with
  | none => 0
  | some (a,b,c) => min 9 (2 * min (M a b) (min (M b c) (M c a)))

def legal (M : Table) (k j w : Nat) : Bool :=
  decide (w ≤ 18 ∧ (0 < w → k ≤ j) ∧ (9 < w → quiet M k j = true)) &&
  (w == 0 || quiet M k j || triples.any fun t =>
    fits M k j t && decide (∀ i l, arc t i l = true → w ≤ 2*M i l))

def value (M : Table) (c : Colour) : Int :=
  let A : Trace.Matrix := fun i j => ↑(M i j)
  4500000 + 100000*(Trace.gain A - 2*(Trace.tr A - A c c)) + 3793000*(6-Trace.tr A)

def payment (M : Table) (k a b : Nat) : Int :=
  fee M k + ↑(peak k) + (73080*(a:Int)+75000*(b:Int)) +
    (21285 * bonus M k 1 + 15516 * bonus M k 2)

def inspectPair (M : Table) (k a b : Nat) :=
  legal M k 1 a && legal M k 2 b &&
    decide (∀ c, value M c + (if 4 ≤ k then (gain k : Int) - value M c else 0) ≤
      payment M k a b ∧ (4 ≤ k → value M c ≤ (gain k : Int)))

def testPair (M : Table) :=
  let k := sumSix (fun i => M i i)
  if 0 < k ∧ k ≤ 5 then
    let a := rate M k 1
    let b := rate M k 2
    inspectPair M k a b && inspectPair (fun i j => M j i) k a b
  else true

theorem local_table :
    (quads.all fun u => quads.all fun v => testPair (blockPair u v)) = true := by
  native_decide

end K23.DegreeSix
