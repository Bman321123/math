import K23ComparisonCost
import K23CycleCapGeneral

namespace K23.GeneralCycles
open BinarySplits (V Colouring)
variable {t : Nat}

def energy (lam : Int) (f : Colouring t) :=
  Trace.comparisonEnergy t (125000*((t:Int)*t)) (625000*t+lam*t-200000) f

def reward (t : Nat) (lam : Int) (k : Nat) : Int :=
  if k < t then Trace.linearGain t lam k else 0

def costs (lam : Int) (f : Colouring t) (x y : V t) :=
  if x ≠ y ∧ t ≤ 2*count f x y then reward t lam (count f x y) - energy lam f x y else 0

theorem energy_sum (lam : Int) (f : Colouring t) (hf : Balanced (6*t+1) t f) :
    Trace.off (energy lam f) = ((6*t+1:Nat):Int)*(6*t)*(125000*((t:Int)*t)-500000*t) := by
  unfold energy
  rw [Trace.comparison_energy_sum _ _ f hf]
  let T : Int := t
  let N : Int := ↑(6*t+1:Nat)
  have ne : N = 6*T+1 := by omega
  have slope : N*(N*T)-N*T-(N*(6*(T*T)+N)-N*(6*T+1)) = 0 := by
    have nt : N*T = 6*(T*T)+T := by rw [ne,Int.add_mul,Int.one_mul,Int.mul_assoc]
    rw [nt,← ne,Int.mul_add,Int.mul_add N _ N]
    omega
  change N*N*(125000*(T*T))-N*(125000*(T*T))-100000*(N*(30*T*T))+
    _*(N*(N*T)-N*T-(N*(6*(T*T)+N)-N*(6*T+1))) = N*(6*T)*(125000*(T*T)-500000*T)
  rw [slope,Int.mul_zero,Int.add_zero,← Int.sub_mul,show N*N-N = N*(N-1) by rw [Int.mul_sub,Int.mul_one],show N-1 = 6*T by omega,Int.mul_sub]
  congr 1
  show 100000*(N*(30*T*T)) = N*(6*T)*(500000*T)
  calc
    _ = (100000*30)*(N*(T*T)) := by ac_rfl
    _ = (6*500000)*(N*(T*T)) := by rfl
    _ = _ := by ac_rfl

theorem tr_cap {n : Nat} {f : Fin n → Fin n → Colour} (hf : Balanced n t f)
    {x y : Fin n} (xy : x ≠ y) : Trace.tr (Trace.comparison f x y) ≤ 6*(t:Int) := by
  have cap (i : Colour) : comparison f x y i i ≤ t := by
    have h := comparison_row f x y xy hf i
    have expr (g : Colour → Nat) : sumSix g =
        g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + 0))))) := rfl
    rw [expr] at h
    have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by clear h; revert i; decide
    rcases casesI with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  rw [Trace.trace_agreement]
  change ((comparison f x y 0 0 + (comparison f x y 1 1 + (comparison f x y 2 2 +
    (comparison f x y 3 3 + (comparison f x y 4 4 + (comparison f x y 5 5 + 0))))) : Nat) : Int) ≤ _
  have := cap 0
  have := cap 1
  have := cap 2
  have := cap 3
  have := cap 4
  have := cap 5
  omega

theorem cost_eq (lam : Int) {f : Colouring t} {x y : V t} (xy : x ≠ y)
    (hi : t ≤ 2*count f x y) :
    costs lam f x y = Trace.cost (Trace.comparison f x y) t lam (f x y) := by
  have e := Trace.energy_cost (t := t) f x y lam
  simp only [Trace.trace_agreement,Int.ofNat_lt] at e
  unfold costs
  rw [if_pos ⟨xy,hi⟩]
  unfold reward count energy
  omega

theorem nonneg {lam : Int} (ln : 0 ≤ lam) {f : Colouring t} (hf : Balanced (6*t+1) t f)
    (avoid : ¬Rainbow f) (x y : V t) : 0 ≤ costs lam f x y := by
  by_cases h : x ≠ y ∧ t ≤ 2*count f x y
  · rw [cost_eq lam h.1 h.2]
    obtain ⟨a,b⟩ := Trace.comparison_diag_le f hf h.1
    apply Trace.cost_nonnegative _ _ _ _ (by omega) ln _ (tr_cap hf h.1) a b
    exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (Trace.comparison_norm f hf avoid h.1))
  simp [costs,h]

end K23.GeneralCycles
