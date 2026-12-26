import EightEnergy
import K23Restore

namespace K23.DegreeEight
open Wedge

abbrev Table := Colour → Colour → Nat
def quiet (M : Table) (k j : Nat) :=
  decide (∀ i l, k + DegreeSix.skew (M i l) (M l i) < 8-j)

def basePrice (k : Nat) : Int :=
  ([0,12000000,8793600,7424000,6272000,5120000,3776000] : List Int )[k]?.getD 0

def price (M : Table) (k : Nat) : Int :=
  if 2 ≤ k ∧ k ≤ 4 ∧ quiet M k 1 then 11648000 else basePrice k

def prices (f : Coloring) (x y : V) := price (comparison f x y) (count f x y)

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
  change 8000000 + 100000*(Trace.gain A - 2*(Trace.tr A - A (p (f x y)) (p (f x y)))) +
    5100000*(8-Trace.tr A) = _
  unfold Trace.gain
  rw [entries,trace,norm]
  rfl

theorem costs_recolour (f : Coloring) (p : Colour → Colour)
    (ii : inj p) (sur : onto p) (x y : V) :
    costs (recolour f p) x y = costs f x y := by
  have h : count (recolour f p) x y = count f x y := counts f p ii x y
  simp only [costs,h,energy_recolour f p ii sur]

theorem energy_sym {f : Coloring} (hf : Balanced 49 8 f) (x y : V) :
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
  change 8000000 + 100000*(Trace.gain A - 2*(Trace.tr A - A (f x y) (f x y))) +
    5100000*(8-Trace.tr A) = _
  change _ = 8000000 + 100000*(Trace.gain B - 2*(Trace.tr B - B (f y x) (f y x))) +
    5100000*(8-Trace.tr B)
  unfold Trace.gain
  rw [ht,hn,transpose,hf.1 x y]

theorem costs_sym {f : Coloring} (hf : Balanced 49 8 f) (x y : V) :
    costs f x y = costs f y x := by
  simp only [costs,count_sym hf x y,energy_sym hf x y,ne_comm]

theorem quiet_recolour (f : Coloring) (p : Colour → Colour)
    (ii : inj p) (sur : onto p) (x y : V) (k j : Nat) :
    quiet (comparison (recolour f p) x y) k j = quiet (comparison f x y) k j := by
  apply Bool.eq_iff_iff.mpr
  simp only [quiet,decide_eq_true_eq]
  rw [DegreeSix.universal sur (fun i l => k + DegreeSix.skew (comparison (recolour f p) x y i l)
    (comparison (recolour f p) x y l i) < 8-j)]
  simp only [comp f p ii]

theorem prices_recolour (f : Coloring) (p : Colour → Colour)
    (ii : inj p) (sur : onto p) (x y : V) :
    prices (recolour f p) x y = prices f x y := by
  have h : count (recolour f p) x y = count f x y := counts f p ii x y
  simp only [prices,price,h,quiet_recolour f p ii sur]

theorem prices_sym {f : Coloring} (hf : Balanced 49 8 f) (x y : V) :
    prices f x y = prices f y x := by
  simp only [prices,price,count_sym hf x y,quiet,comparison_swap f x y hf]
  simp [DegreeSix.skew,Nat.add_comm]

theorem price_bounds (M : Table) (k : Nat) : 0 ≤ price M k ∧ price M k ≤ 12000000 := by
  by_cases h : k < 7
  · have test : ∀ k : Fin 7, ∀ boost : Bool,
      0 ≤ (if 2 ≤ k.val ∧ k.val ≤ 4 ∧ boost then 11648000 else basePrice k.val) ∧
      (if 2 ≤ k.val ∧ k.val ≤ 4 ∧ boost then 11648000 else basePrice k.val) ≤ 12000000 := by native_decide
    exact test ⟨k,h⟩ (quiet M k 1)
  · have eq : basePrice k = 0 := by unfold basePrice; rw [getElem?_neg] <;> first | rfl | (change ¬ k < 7; omega)
    simp [price,show ¬ k ≤ 4 by omega,eq]

theorem price_zero (M : Table) (k : Nat) (h : 7 ≤ k) : price M k = 0 := by
  have eq : basePrice k = 0 := by unfold basePrice; rw [getElem?_neg] <;> first | rfl | (change ¬ k < 7; omega)
  simp [price,show ¬ k ≤ 4 by omega,eq]

end K23.DegreeEight
