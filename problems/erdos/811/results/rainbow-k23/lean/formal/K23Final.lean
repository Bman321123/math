import K23Cycles

namespace K23.DegreeSix

def cycleCost (a b : Rates) (x y : V) : Int := 73080*(a x y : Int) + 75000*(b x y : Int)

theorem cycleInt {f : Coloring} {j : Nat} {W : Rates}
    (hf : Balanced 37 6 f) (avoid : ¬Rainbow f)
    (c : LocalCycles f j W) (hj : 1 ≤ j) (hj' : j ≤ 2) :
    Trace.off (fun x y => (W x y : Int)) ≤ 37*72 := by
  have d (x : V) : W x x = 0 := by
    by_cases h : 0 < W x x
    · exact False.elim ((of_decide_eq_true (c.edge x x h)).1 rfl)
    omega
  have h := cycleBound hf avoid c hj hj'
  have cast : (Paths.total Twins.vertices (fun x => Paths.total Twins.vertices (W x)) : Int)
      ≤ 37*72 := by omega
  rw [Trace.off_sum]
  simp only [d,Int.natCast_zero,Trace.zero,Int.sub_zero]
  simp only [Paths.lift_sum] at cast
  exact cast

structure Estimates (f : Coloring) where
  F : Weight
  C : Weight
  w₁ : Rates
  w₂ : Rates
  first : LocalCycles f 1 w₁
  second : LocalCycles f 2 w₂
  sym : ∀ x y, F x y = F y x
  lo : ∀ x y, 0 ≤ F x y
  hi : ∀ x y, F x y ≤ (7290000 : Nat)
  nonneg : ∀ x y, 0 ≤ C x y
  endpoints : ∀ x y z, x ≠ z → x ≠ y → z ≠ y → min (F x y) (F z y) ≤ C x z
  localBound : ∀ x y, x ≠ y → Trace.energy f x y + C x y ≤
    F x y + residual f x y + cycleCost w₁ w₂ x y + marks f x y

theorem contradiction (f : Coloring) (hf : Balanced 37 6 f) (avoid : ¬ Rainbow f) (e : Estimates f) : False := by
  have tri := Triangle.degreeSix hf avoid
  have size := capProof hf avoid
  have score := scoreSum f hf tri
  have paths := Paths.transfer 7290000 e.F e.C e.sym e.lo e.hi e.nonneg e.endpoints
  have bound := Paths.off_le (F := fun x y => Trace.energy f x y + e.C x y)
    (C := fun x y => e.F x y + residual f x y + cycleCost e.w₁ e.w₂ x y + marks f x y) e.localBound
  simp only [Trace.off_add, Trace.energy_sum f hf] at bound
  have a : Trace.off (fun x y => (e.w₁ x y : Int)) ≤ 37*72 := cycleInt hf avoid e.first (by decide) (by decide)
  have b : Trace.off (fun x y => (e.w₂ x y : Int)) ≤ 37*72 := cycleInt hf avoid e.second (by decide) (by decide)
  have sum : Trace.off (cycleCost e.w₁ e.w₂) ≤ 73080*(37*72) + 75000*(37*72) := by
    unfold cycleCost
    rw [Trace.off_add,Trace.off_scale,Trace.off_scale]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left a (by decide))
      (Int.mul_le_mul_of_nonneg_left b (by decide))
  have hm := markedEstimate f hf tri size
  unfold P at score
  omega

end K23.DegreeSix
