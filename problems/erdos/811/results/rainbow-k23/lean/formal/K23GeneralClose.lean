import K23GeneralEnergy
import K23RateRestore
import K23Transfer

namespace K23.GeneralCycles
open BinarySplits (V Colouring vertices)
variable {t : Nat} {f : Colouring t}

abbrev Layers := List (Nat × Nat)
def pay (w : Nat → Nat) : Layers → Int
  | [] => 0
  | (j,a)::xs => (a:Int)*w j + pay w xs

def budget (t : Nat) : Layers → Int
  | [] => 0
  | (_,a)::xs => (a:Int)*↑((6*t+1)*(limit t*(t*t))) + budget t xs

theorem cycleInt {j : Nat} {W : Rates t}
    (hf : Balanced (6*t+1) t f) (ht : 2 ≤ t) (avoid : ¬Rainbow f)
    (c : LocalCycles f j W) (hj : 2*j < t) :
    Trace.off (fun x y => (W x y : Int)) ≤ ↑((6*t+1)*(limit t*(t*t))) := by
  have d (x : V t) : W x x = 0 := by
    by_cases h : 0 < W x x
    · exact False.elim ((of_decide_eq_true (c.edge x x h)).1 rfl)
    omega
  have cast := Int.ofNat_le.mpr (cycleBound hf ht avoid c hj)
  rw [Trace.off_sum]
  simp only [d,Int.natCast_zero,Trace.zero,Int.sub_zero]
  simp only [Paths.lift_sum] at cast
  exact cast

theorem sum_budget (hf : Balanced (6*t+1) t f) (ht : 2 ≤ t) (avoid : ¬Rainbow f)
    (w : V t → V t → Nat → Nat) (layers : Layers)
    (ok : ∀ p ∈ layers, 2*p.1 < t ∧ LocalCycles f p.1 (fun x y => w x y p.1)) :
    Trace.off (fun x y => pay (w x y) layers) ≤ budget t layers := by
  induction layers with
  | nil => simp [pay,budget,Trace.off,Trace.pairs,Trace.zero]
  | cons p l ih =>
    obtain ⟨j,a⟩ := p
    obtain ⟨hj,c⟩ := ok (j,a) (by simp)
    simp only [pay,budget,Trace.off_add,Trace.off_scale]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (cycleInt hf ht avoid c hj)
      (Int.ofNat_nonneg a)) (ih fun p hp => ok p (List.mem_cons_of_mem _ hp))

structure Paid (lam : Int) (price residual : Nat → Int) (layers : Layers)
    (f : Colouring t) (x y : V t) (w : Nat → Nat) : Prop where
  good : ∀ p ∈ layers, Good f x y p.1 (w p.1)
  total : x ≠ y → energy lam f x y + costs lam f x y ≤
    price (count f x y) + residual (count f x y) + pay w layers

theorem close {lam : Int} {price residual : Nat → Int} {layers : Layers} {cap : Nat} {P : Int}
    (hf : Balanced (6*t+1) t f) (ht : 2 ≤ t) (avoid : ¬Rainbow f)
    (ln : 0 ≤ lam) (levels : ∀ p ∈ layers, 2*p.1 < t)
    (bounds : ∀ k, 0 ≤ price k ∧ price k ≤ cap)
    (endpoint : ∀ x y z, x ≠ z → x ≠ y → z ≠ y →
      min (price (count f x y)) (price (count f z y)) ≤ costs lam f x z)
    (weight : 2*Trace.off (fun x y => residual (count f x y)) ≤ P)
    (both : ∀ x y, ∃ w, Paid lam price residual layers f x y w ∧ Paid lam price residual layers f y x w)
    (strict : P + 2*(((6*t+1:Nat):Int)*cap + budget t layers) <
      2*(((6*t+1:Nat):Int)*(6*t)*(125000*((t:Int)*t)-500000*t))) : False := by
  let pick := fun x y => Classical.choose (both x y)
  let w := fun (x y : V t) => if x.val ≤ y.val then pick x y else pick y x
  have sym (x y : V t) : w x y = w y x := by
    by_cases e : x = y
    · rw [e]
    have ne : x.val ≠ y.val := fun h => e (Fin.ext h)
    unfold w
    split <;> split <;> first | rfl | omega
  have ok (x y : V t) : Paid lam price residual layers f x y (w x y) := by
    unfold w
    split
    · exact (Classical.choose_spec (both x y)).1
    · exact (Classical.choose_spec (both y x)).2
  have b := sum_budget hf ht avoid w layers (fun p hp =>
    ⟨levels p hp,fun x y => congrFun (sym x y) p.1,fun x y => ((ok x y).good p hp).bound,
      fun x y => ((ok x y).good p hp).edge,fun x y => ((ok x y).good p hp).large,
      fun x y => ((ok x y).good p hp).shape⟩)
  have e := Paths.transfer cap (fun x y => price (count f x y)) (costs lam f)
    (fun x y => congrArg price (count_sym hf x y))
    (fun x y => (bounds _).1) (fun x y => (bounds _).2) (nonneg ln hf avoid) endpoint
  have payment := Paths.off_le (fun x y => (ok x y).total)
  simp only [Trace.off_add,energy_sum lam f hf] at payment
  omega

end K23.GeneralCycles
