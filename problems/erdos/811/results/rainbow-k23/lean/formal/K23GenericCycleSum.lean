import K23CycleSum

namespace K23.Paths

theorem cycle_sum_scaled {α : Type} (v : List α) (L B : Nat) (W : α → α → Nat)
    (sym : ∀ x y, W x y = W y x) (bound : ∀ x y, W x y ≤ 2*B)
    (heavy : ∀ x y, B < W x y →
      degree v (positiveEdges W) x + degree v (positiveEdges W) y ≤ L)
    (large : ∀ x, L < degree v (positiveEdges W) x → total v (W x) ≤ B*L) :
    total v (fun x => total v (W x)) ≤ v.length*(B*L) := by
  let E := positiveEdges W
  let D := fun x y => decide (B < W x y)
  let p := fun x => L - degree v E x
  have symD (x y : α) : D x y = D y x := by unfold D; rw [sym x y]
  have sub (y : α) : degree v D y ≤ degree v E y := by
    apply mono; intro z _
    simp only [D,E,positiveEdges,decide_eq_true_eq]
    split <;> split <;> omega
  have cap := capacity (v := v) D symD p (by
    intro x y _ _ edge
    have h : degree v E x+degree v E y ≤ L := heavy x y (of_decide_eq_true edge)
    exact Nat.le_trans (sub y) (by unfold p; omega))
  have row (x : α) : total v (W x) + B*p x ≤ B*L+B*degree v D x := by
    unfold p
    by_cases hx : L < degree v E x
    · have h := large x hx
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hx),Nat.mul_zero,Nat.add_zero]
      exact Nat.le_trans h (Nat.le_add_right _ _)
    have pair (y : α) : W x y ≤ B*(if E x y then 1 else 0)+B*(if D x y then 1 else 0) := by
      have h := bound x y
      simp only [D,E,positiveEdges,decide_eq_true_eq]
      split <;> split <;>
        simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add] <;> omega
    have est := mono v (fun y _ => pair y)
    rw [add,mul,mul] at est
    change total v (W x) ≤ B*degree v E x+B*degree v D x at est
    have eq : B*degree v E x+B*(L-degree v E x) = B*L := by
      rw [←Nat.mul_add,show degree v E x+(L-degree v E x)=L by omega]
    omega
  have h := mono v (fun x _ => row x)
  have co (s : List α) (k : Nat) : total s (fun _ => k) = s.length*k := by
    induction s <;> simp_all [total,Nat.add_mul,Nat.add_comm]
  simp only [add] at h
  rw [mul v B p,mul v B (degree v D),co] at h
  have cap' := Nat.mul_le_mul_left B cap
  omega

end K23.Paths
