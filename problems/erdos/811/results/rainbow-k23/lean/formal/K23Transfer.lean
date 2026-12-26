import K23Trace
import K23Paths

/-! The weighted path inequality. The edge prices and the endpoint costs
are scaled integers. One application of path_count pays for each layer. -/
namespace K23.Paths
variable {n : Nat}

private theorem total_le {α : Type} (v : List α) {f g : α → Int} (h : ∀ x, f x ≤ g x) :
    Trace.total v f ≤ Trace.total v g := by
  induction v with
  | nil => exact Int.le_refl _
  | cons x l ih => exact Int.add_le_add (h x) ih

theorem lift_sum {α : Type} (v : List α) (f : α → Nat) :
    (total v f : Int) = Trace.total v (fun x => (f x : Int)) := by
  induction v with
  | nil => rfl
  | cons x l ih => simp only [total, Trace.total, List.map_cons, List.sum_cons,
      Int.natCast_add] at *; rw [ih]

theorem count_steps (A : Fin n → Fin n → Int) (E : Fin n → Fin n → Bool)
    (h : ∀ x y, E x y → x ≠ y) :
    Trace.off A + (total (List.finRange n) (degree (List.finRange n) E) : Int) =
      Trace.off (fun x y => A x y + if E x y then 1 else 0) := by
  unfold Trace.off Trace.pairs degree
  simp only [lift_sum, ← Trace.add]
  congr 1
  funext x
  congr 1
  funext y
  by_cases e : x = y
  · simp [e, show ¬E y y from fun a => h y y a rfl]
  · simp [e, apply_ite Nat.cast]

theorem off_le {F C : Fin n → Fin n → Int} (h : ∀ x y, x ≠ y → F x y ≤ C x y) :
    Trace.off F ≤ Trace.off C := by
  unfold Trace.off Trace.pairs
  apply total_le
  intro x
  apply total_le
  intro y
  by_cases e : x = y
  · simp [e]
  · simp [e, h x y e]

theorem transfer (cap : Nat) (F C : Fin n → Fin n → Int)
    (sym : ∀ x y, F x y = F y x) (lo : ∀ x y, 0 ≤ F x y) (hi : ∀ x y, F x y ≤ cap)
    (nn : ∀ x y, 0 ≤ C x y)
    (endpoints : ∀ x y z, x ≠ z → x ≠ y → z ≠ y → min (F x y) (F z y) ≤ C x z) :
    Trace.off F ≤ Trace.off C + (n : Int)*cap := by
  induction cap generalizing F C with
  | zero =>
    simp only [Int.natCast_zero, Int.mul_zero, Int.add_zero]
    exact off_le fun x y _ => Int.le_trans (hi x y) (nn x y)
  | succ k ih =>
    let G := fun x y => max (F x y - 1) 0
    let B := fun x y => max (C x y - 1) 0
    let E := fun x y => decide (x ≠ y ∧ 0 < F x y)
    let D := common (List.finRange n) E
    have esym : ∀ x y, E x y = E y x := by
      intro x y
      unfold E
      rw [sym x y]; simp only [ne_comm (a := x) (b := y)]
    have step := ih G B (by intro x y; unfold G; rw [sym x y])
      (by intro x y; unfold G; omega)
      (by intro x y; have := hi x y; unfold G; omega)
      (by intro x y; unfold B; omega)
      (by
        intro x y z hx hy hz
        have := endpoints x y z hx hy hz
        unfold G B
        omega)
    have paths := path_count E esym
    have start : Trace.off F ≤
        Trace.off G + (total (List.finRange n) (degree (List.finRange n) E) : Int) := by
      rw [count_steps G E (fun x y h => (of_decide_eq_true h).1)]
      apply off_le
      intro x y e
      simp [E,G,e]
      split <;> omega
    have finish : Trace.off B + (total (List.finRange n) (degree (List.finRange n) D) : Int)
        ≤ Trace.off C := by
      have de : ∀ x z, D x z → x ≠ z := by
        intro x z h
        simp only [D, common, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1
      rw [count_steps B D de]
      apply off_le
      intro x z e
      have nz := nn x z
      unfold B
      split
      · rename_i h
        simp only [D, common, E, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
        obtain ⟨_,y,_,⟨xy,p⟩,zy,q⟩ := h
        have := endpoints x y z e xy zy
        omega
      · omega
    change total (List.finRange n) (degree (List.finRange n) E) ≤
      total (List.finRange n) (degree (List.finRange n) D) + n at paths
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
    omega

end K23.Paths
