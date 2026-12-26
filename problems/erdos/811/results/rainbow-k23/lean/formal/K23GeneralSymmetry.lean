import K23GeneralEnergy
import K23Relabel

namespace K23.GeneralCycles
open Wedge
open BinarySplits (Colouring V)
variable {t : Nat} (lam : Int)

theorem energy_recolour (f : Colouring t) (p : Colour → Colour)
    (ii : inj p) (sur : onto p) (x y : V t) :
    energy lam (recolour f p) x y = energy lam f x y := by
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
  change 125000*((t:Int)*t) + 100000*(Trace.gain A - 2*(Trace.tr A - A (p (f x y)) (p (f x y)))) +
    (625000*t+lam*t-200000)*((t:Int)-Trace.tr A) = _
  unfold Trace.gain
  rw [entries,trace,norm]
  rfl

theorem costs_recolour (f : Colouring t) (p : Colour → Colour)
    (ii : inj p) (sur : onto p) (x y : V t) :
    costs lam (recolour f p) x y = costs lam f x y := by
  have h : count (recolour f p) x y = count f x y := counts f p ii x y
  simp only [costs,h,energy_recolour lam f p ii sur]

theorem energy_sym {f : Colouring t} (hf : Balanced (6*t+1) t f) (x y : V t) :
    energy lam f x y = energy lam f y x := by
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
  change 125000*((t:Int)*t) + 100000*(Trace.gain A - 2*(Trace.tr A - A (f x y) (f x y))) +
    (625000*t+lam*t-200000)*((t:Int)-Trace.tr A) = _
  change _ = 125000*((t:Int)*t) + 100000*(Trace.gain B - 2*(Trace.tr B - B (f y x) (f y x))) +
    (625000*t+lam*t-200000)*((t:Int)-Trace.tr B)
  unfold Trace.gain
  rw [ht,hn,transpose,hf.1 x y]

theorem costs_sym {f : Colouring t} (hf : Balanced (6*t+1) t f) (x y : V t) :
    costs lam f x y = costs lam f y x := by
  simp only [costs,count_sym hf x y,energy_sym lam hf x y,ne_comm]

end K23.GeneralCycles
