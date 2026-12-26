import FourteenPaid
import FourteenLocalCheck
import FourteenEndpoint

namespace K23.DegreeFourteen

theorem cycleInt {f : Coloring} {j : Nat} {W : Rates}
    (hf : Balanced 85 14 f) (avoid : ¬Rainbow f)
    (c : LocalCycles f j W) (hj : 1 ≤ j) (hj' : j ≤ 6) :
    Trace.off (fun x y => (W x y : Int)) ≤ 85*3528 := by
  have d (x : V) : W x x = 0 := by
    by_cases h : 0 < W x x
    · exact False.elim ((of_decide_eq_true (c.edge x x h)).1 rfl)
    omega
  have h := cycleBound hf avoid c hj hj'
  have cast : (Paths.total TwinsFourteen.vertices (fun x => Paths.total TwinsFourteen.vertices (W x)) : Int)
      ≤ 85*3528 := by omega
  rw [Trace.off_sum]
  simp only [d,Int.natCast_zero,Trace.zero,Int.sub_zero]
  simp only [Paths.lift_sum] at cast
  exact cast

def ResidualBound : Prop :=
  ∀ f : Coloring, Balanced 85 14 f → ¬ Rainbow f →
    2 * Trace.off (residual f) ≤ 85*85*27503480

theorem degree_fourteen_of (weightBound : ResidualBound)
    (f : Coloring) (hf : Balanced 85 14 f) : Rainbow f := by
  apply Classical.byContradiction
  intro avoid
  let pick := fun x y => Classical.choose (paid_both local_table hf avoid x y)
  let w := fun (x y : V) => if x.val ≤ y.val then pick x y else pick y x
  have sym (x y : V) : w x y = w y x := by
    by_cases e : x = y
    · rw [e]
    have ne : x.val ≠ y.val := fun h => e (Fin.ext h)
    unfold w
    split <;> split <;> first | rfl | omega
  have ok (x y : V) : Paid f x y (w x y).1 (w x y).2.1 (w x y).2.2.1 (w x y).2.2.2.1 (w x y).2.2.2.2 := by
    unfold w
    split
    · exact (Classical.choose_spec (paid_both local_table hf avoid x y)).1
    · exact (Classical.choose_spec (paid_both local_table hf avoid y x)).2
  have cycles (j : Nat) (u : Nat × Nat × Nat × Nat × Nat → Nat)
      (h : ∀ x y, Good f x y j (u (w x y))) : LocalCycles f j (fun x y => u (w x y)) :=
    ⟨fun x y => congrArg u (sym x y),fun x y => (h x y).bound,
      fun x y => (h x y).edge,fun x y => (h x y).large,fun x y => (h x y).shape⟩
  have e := Paths.transfer 29400000 (prices f) (costs f) (prices_sym hf)
    (fun x y => (price_bounds (count f x y)).1) (fun x y => (price_bounds (count f x y)).2)
    (fun x y => (ok x y).nonneg)
    (fun x y z xz xy zy => by
      rw [prices_sym hf x y,prices_sym hf z y]
      exact endpoints hf avoid (fun u v => (ok u v).nonneg) y x z xz xy.symm zy.symm)
  have r := weightBound f hf avoid
  have a := cycleInt hf avoid (cycles 2 Prod.fst (fun x y => (ok x y).first)) (by decide) (by decide)
  have b := cycleInt hf avoid (cycles 3 (fun p => p.2.1) (fun x y => (ok x y).second)) (by decide) (by decide)
  have c := cycleInt hf avoid (cycles 4 (fun p => p.2.2.1) (fun x y => (ok x y).third)) (by decide) (by decide)
  change Trace.off (fun x y => ((w x y).2.1 : Int)) ≤ _ at b
  change Trace.off (fun x y => ((w x y).2.2.1 : Int)) ≤ _ at c
  have d := cycleInt hf avoid (cycles 5 (fun p => p.2.2.2.1) (fun x y => (ok x y).fourth)) (by decide) (by decide)
  change Trace.off (fun x y => ((w x y).2.2.2.1 : Int)) ≤ _ at d
  have e5 := cycleInt hf avoid (cycles 6 (fun p => p.2.2.2.2) (fun x y => (ok x y).fifth)) (by decide) (by decide)
  change Trace.off (fun x y => ((w x y).2.2.2.2 : Int)) ≤ _ at e5
  have payment := Paths.off_le (fun x y => (ok x y).total)
  simp only [cyclePayment,Trace.off_add,Trace.off_scale,energy_sum f hf] at payment
  omega

end K23.DegreeFourteen
