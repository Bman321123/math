import K23CycleSum

namespace K23.Paths

local notation "verts" => (List.finRange 73)

theorem cycle_sum_twelve (W : Fin 73 → Fin 73 → Nat)
    (sym : ∀ x y, W x y = W y x) (bound : ∀ x y, W x y ≤ 288)
    (heavy : ∀ x y, 144 < W x y →
      degree verts (positiveEdges W) x + degree verts (positiveEdges W) y ≤ 15)
    (large : ∀ x, 15 < degree verts (positiveEdges W) x → total verts (W x) ≤ 2160) :
    total verts (fun x => total verts (W x)) ≤ 73*2160 := by
  let E := positiveEdges W
  let D := fun x y => decide (144 < W x y)
  let p := fun x => 15 - degree verts E x
  have symD (x y) : D x y = D y x := by unfold D; rw [sym x y]
  have sub (y : Fin 73) : degree verts D y ≤ degree verts E y := by
    apply mono
    intro z _
    simp only [D,E,positiveEdges,decide_eq_true_eq]
    split <;> split <;> omega
  have cap := capacity (v := verts) D symD p (by
    intro x y _ _ edge
    have h : degree verts E x + degree verts E y ≤ 15 := heavy x y (of_decide_eq_true edge)
    exact Nat.le_trans (sub y) (by unfold p; omega))
  have row (x : Fin 73) :
      total verts (W x) + 144*p x ≤ 2160 + 144*degree verts D x := by
    unfold p
    by_cases hx : 15 < degree verts E x
    · have h := large x hx
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hx)]
      omega
    have pair (y : Fin 73) : W x y ≤
        144*(if E x y then 1 else 0) + 144*(if D x y then 1 else 0) := by
      have := bound x y
      simp only [D,E,positiveEdges,decide_eq_true_eq]
      split <;> split <;> omega
    have est := mono verts (fun y _ => pair y)
    rw [add,mul,mul] at est
    change total verts (W x) ≤ 144*degree verts E x + 144*degree verts D x at est
    omega
  have h := mono verts (fun x _ => row x)
  rw [add,mul,add,mul] at h
  have fixed : total verts (fun _ => 2160) = 73*2160 := by decide
  omega

end K23.Paths
