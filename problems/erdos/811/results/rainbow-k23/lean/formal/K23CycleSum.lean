import K23Paths

/-! Cycle weights at degree six, scaled by nine. Edges heavier than
nine can use up to nine more units of their neighbours' spare capacity. -/
namespace K23.Paths

def positiveEdges {α : Type} (W : α → α → Nat) (x y : α) :=
  decide (0 < W x y)

local notation "verts" => (List.finRange 37)

theorem cycle_sum (W : Fin 37 → Fin 37 → Nat)
    (sym : ∀ x y, W x y = W y x) (bound : ∀ x y, W x y ≤ 18)
    (heavy : ∀ x y, 9 < W x y →
      degree verts (positiveEdges W) x + degree verts (positiveEdges W) y ≤ 8)
    (large : ∀ x, 8 < degree verts (positiveEdges W) x → total verts (W x) ≤ 72) :
    total verts (fun x => total verts (W x)) ≤ 37*72 := by
  let E := positiveEdges W
  let D := fun x y => decide (9 < W x y)
  let p := fun x => 8 - degree verts E x
  have symD (x y) : D x y = D y x := by unfold D; rw [sym x y]
  have sub (y : Fin 37) : degree verts D y ≤ degree verts E y := by
    apply mono
    intro z _
    simp only [D,E,positiveEdges,decide_eq_true_eq]
    split <;> split <;> omega
  have cap := capacity (v := verts) D symD p (by
    intro x y _ _ edge
    have h : degree verts E x + degree verts E y ≤ 8 := heavy x y (of_decide_eq_true edge)
    exact Nat.le_trans (sub y) (by unfold p; omega))
  have row (x : Fin 37) :
      total verts (W x) + 9*p x ≤ 72 + 9*degree verts D x := by
    unfold p
    by_cases hx : 8 < degree verts E x
    · have h := large x hx
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hx)]
      omega
    have pair (y : Fin 37) : W x y ≤
        9*(if E x y then 1 else 0) + 9*(if D x y then 1 else 0) := by
      have := bound x y
      simp only [D,E,positiveEdges,decide_eq_true_eq]
      split <;> split <;> omega
    have est := mono verts (fun y _ => pair y)
    rw [add,mul,mul] at est
    change total verts (W x) ≤ 9*degree verts E x + 9*degree verts D x at est
    omega
  have h := mono verts (fun x _ => row x)
  rw [add,mul,add,mul] at h
  have fixed : total verts (fun _ => 72) = 37*72 := by decide
  omega

end K23.Paths
