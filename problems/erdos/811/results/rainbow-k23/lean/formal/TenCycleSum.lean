import K23CycleSum

namespace K23.Paths

local notation "verts" => (List.finRange 61)

theorem cycle_sum_ten (W : Fin 61 → Fin 61 → Nat)
    (sym : ∀ x y, W x y = W y x) (bound : ∀ x y, W x y ≤ 200)
    (heavy : ∀ x y, 100 < W x y →
      degree verts (positiveEdges W) x + degree verts (positiveEdges W) y ≤ 13)
    (large : ∀ x, 13 < degree verts (positiveEdges W) x → total verts (W x) ≤ 1300) :
    total verts (fun x => total verts (W x)) ≤ 61*1300 := by
  let E := positiveEdges W
  let D := fun x y => decide (100 < W x y)
  let p := fun x => 13 - degree verts E x
  have symD (x y) : D x y = D y x := by unfold D; rw [sym x y]
  have sub (y : Fin 61) : degree verts D y ≤ degree verts E y := by
    apply mono
    intro z _
    simp only [D,E,positiveEdges,decide_eq_true_eq]
    split <;> split <;> omega
  have cap := capacity (v := verts) D symD p (by
    intro x y _ _ edge
    have h : degree verts E x + degree verts E y ≤ 13 := heavy x y (of_decide_eq_true edge)
    exact Nat.le_trans (sub y) (by unfold p; omega))
  have row (x : Fin 61) :
      total verts (W x) + 100*p x ≤ 1300 + 100*degree verts D x := by
    unfold p
    by_cases hx : 13 < degree verts E x
    · have h := large x hx
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hx)]
      omega
    have pair (y : Fin 61) : W x y ≤
        100*(if E x y then 1 else 0) + 100*(if D x y then 1 else 0) := by
      have := bound x y
      simp only [D,E,positiveEdges,decide_eq_true_eq]
      split <;> split <;> omega
    have est := mono verts (fun y _ => pair y)
    rw [add,mul,mul] at est
    change total verts (W x) ≤ 100*degree verts E x + 100*degree verts D x at est
    omega
  have h := mono verts (fun x _ => row x)
  rw [add,mul,add,mul] at h
  have fixed : total verts (fun _ => 1300) = 61*1300 := by decide
  omega

end K23.Paths
