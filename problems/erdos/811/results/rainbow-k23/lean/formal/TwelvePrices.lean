import TwelveEnergy
import K23Relabel

namespace K23.DegreeTwelve
open Wedge

def basePrice (k : Nat) : Int :=
  ([0,21600000,20980800,18446400,16444800,14644800,13003200,11462400,7732800,4838400] : List Int)[k]?.getD 0

def prices (f : Coloring) (x y : V) := basePrice (count f x y)

theorem energy_recolour (f : Coloring) (p : Colour → Colour)
    (ii : inj p) (sur : onto p) (x y : V) :
    energy (recolour f p) x y = energy f x y := by
  let A := Trace.comparison (recolour f p) x y
  let B := Trace.comparison f x y
  have entries (i j : Colour) : A (p i) (p j) = B i j := by
    unfold A B
    rw [DegreeSix.sameEntries, DegreeSix.sameEntries, comp f p ii]
  have trace : Trace.tr A = Trace.tr B := by
    unfold Trace.tr
    rw [palette_relabel p ii sur (fun i => A i i)]
    simp only [entries]
  have norm : Trace.norm A = Trace.norm B := by
    unfold Trace.norm Trace.pairs
    rw [palette_relabel p ii sur (fun i => Trace.total Trace.palette fun j => A i j * A i j)]
    congr 1
    funext i
    rw [palette_relabel p ii sur (fun j => A (p i) j * A (p i) j)]
    simp only [entries]
  change 18000000 + 100000*(Trace.gain A - 2*(Trace.tr A - A (p (f x y)) (p (f x y)))) +
    7660000*(12-Trace.tr A) = _
  unfold Trace.gain
  rw [entries,trace,norm]
  rfl

theorem costs_recolour (f : Coloring) (p : Colour → Colour)
    (ii : inj p) (sur : onto p) (x y : V) :
    costs (recolour f p) x y = costs f x y := by
  have h : count (recolour f p) x y = count f x y := counts f p ii x y
  simp only [costs,h,energy_recolour f p ii sur]

theorem energy_sym {f : Coloring} (hf : Balanced 73 12 f) (x y : V) :
    energy f x y = energy f y x := by
  let A := Trace.comparison f x y
  let B := Trace.comparison f y x
  have transpose (i j : Colour) : A i j = B j i := by
    unfold A B
    rw [DegreeSix.sameEntries, DegreeSix.sameEntries, comparison_swap f x y hf]
  have ht : Trace.tr A = Trace.tr B := by
    unfold Trace.tr
    simp only [transpose]
  have hn : Trace.norm A = Trace.norm B := by
    unfold Trace.norm Trace.pairs
    rw [Trace.swap]
    simp only [transpose]
  change 18000000 + 100000*(Trace.gain A - 2*(Trace.tr A - A (f x y) (f x y))) +
    7660000*(12-Trace.tr A) = _
  change _ = 18000000 + 100000*(Trace.gain B - 2*(Trace.tr B - B (f y x) (f y x))) +
    7660000*(12-Trace.tr B)
  unfold Trace.gain
  rw [ht,hn,transpose,hf.1 x y]

theorem costs_sym {f : Coloring} (hf : Balanced 73 12 f) (x y : V) :
    costs f x y = costs f y x := by
  simp only [costs,count_sym hf x y,energy_sym hf x y,ne_comm]

theorem prices_recolour (f : Coloring) (p : Colour → Colour)
    (ii : inj p) (x y : V) : prices (recolour f p) x y = prices f x y :=
  congrArg basePrice (counts f p ii x y)

theorem prices_sym {f : Coloring} (hf : Balanced 73 12 f) (x y : V) :
    prices f x y = prices f y x := congrArg basePrice (count_sym hf x y)

theorem price_zero (k : Nat) (h : 10 ≤ k) : basePrice k = 0 := by
  unfold basePrice
  rw [getElem?_neg] <;> first | rfl | (change ¬ k < 10; omega)

theorem price_bounds (k : Nat) : 0 ≤ basePrice k ∧ basePrice k ≤ 21600000 := by
  by_cases h : k < 10
  · have test : ∀ k : Fin 10, 0 ≤ basePrice k.val ∧ basePrice k.val ≤ 21600000 := by decide
    exact test ⟨k,h⟩
  · rw [price_zero k (by omega)]
    decide

end K23.DegreeTwelve
