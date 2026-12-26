import K23Paid

namespace K23.DegreeSix

def Endpoint (f : Coloring) : Prop :=
  ∀ x y z, x ≠ z → x ≠ y → z ≠ y → count f x y ≤ 5 → count f z y ≤ 5 →
    count f x z ≤ 9 → min (prices f x y) (prices f z y) ≤ costs f x z

theorem fee_bounds (M : Table) (k : Nat) : 0 ≤ fee M k ∧ fee M k ≤ 7290000 := by
  unfold fee
  repeat split <;> try decide

theorem prices_sym {f : Coloring} (hf : Balanced 37 6 f) (x y : V) :
    prices f x y = prices f y x := by
  have h (k : Nat) : cheap (comparison f x y) k = cheap (comparison f y x) k := by
    apply Bool.eq_iff_iff.mpr
    simp only [cheap,decide_eq_true_eq]
    exact ⟨fun a i j ij => (comparison_swap f x y hf j i) ▸ a j i (Ne.symm ij),
      fun a i j ij => (comparison_swap f y x hf j i) ▸ a j i (Ne.symm ij)⟩
  simp only [prices,fee,h,count_sym f hf x y]

theorem makeEstimates {f : Coloring} (hf : Balanced 37 6 f) (avoid : ¬Rainbow f)
    (ep : Endpoint f) : Nonempty (Estimates f) := by
  let pick := fun x y => Classical.choose (paid_both hf avoid x y)
  let w := fun x y => if x.val ≤ y.val then pick x y else pick y x
  have sym (x y : V) : w x y = w y x := by
    by_cases e : x = y
    · rw [e]
    have ne : x.val ≠ y.val := fun h => e (Fin.ext h)
    unfold w
    split <;> split <;> first | rfl | omega
  have ok (x y : V) : Paid f x y (w x y).1 (w x y).2 := by
    unfold w
    split
    · exact (Classical.choose_spec (paid_both hf avoid x y)).1
    · exact (Classical.choose_spec (paid_both hf avoid y x)).2
  have cycles (j : Nat) (u : Nat × Nat → Nat)
      (h : ∀ x y, Good f x y j (u (w x y))) : LocalCycles f j (fun x y => u (w x y)) :=
    ⟨fun x y => congrArg u (sym x y),fun x y => (h x y).bound,
      fun x y => (h x y).edge,fun x y => (h x y).large,fun x y => (h x y).shape⟩
  refine ⟨⟨prices f,costs f,_,_,cycles 1 Prod.fst (fun x y => (ok x y).first),
    cycles 2 Prod.snd (fun x y => (ok x y).second),prices_sym hf,
    fun x y => (fee_bounds ..).1,fun x y => (fee_bounds ..).2,
    fun x y => (ok x y).nonneg,?_,fun x y => (ok x y).total⟩⟩
  intro x y z xz xy zy
  have nn := (ok x z).nonneg
  have zero (u v : V) (h : ¬ count f u v ≤ 5) : prices f u v = 0 := by
    unfold prices fee
    repeat split <;> first | rfl | omega
  by_cases a : count f x y ≤ 5
  · by_cases b : count f z y ≤ 5
    · by_cases c : count f x z ≤ 9
      · exact ep x y z xz xy zy a b c
      · have e := energy_ge10 hf avoid xz (by omega)
        apply Int.le_trans (Int.min_le_left ..)
        apply Int.le_trans (fee_bounds ..).2
        unfold costs
        rw [if_pos ⟨xz,by omega⟩]
        omega
    · rw [zero z y b]
      exact Int.le_trans (Int.min_le_right ..) nn
  · rw [zero x y a]
    exact Int.le_trans (Int.min_le_left ..) nn

end K23.DegreeSix
