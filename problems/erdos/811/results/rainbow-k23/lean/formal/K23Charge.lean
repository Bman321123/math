import K23WedgeSum

/-! Matrix charges for agreement and directed differences. -/
namespace K23.Wedge

variable {n : Nat} (f : Fin n → Fin n → Colour) (x y : Fin n)

theorem charge_zero : charge f x y (fun _ _ => 0) = 0 := by
  simp [charge, Trace.pairs, Trace.zero]

theorem charge_scale (s : Int) (U : Colour → Colour → Int) :
    charge f x y (fun a b => s * U a b) = s * charge f x y U := by
  unfold charge Trace.pairs
  simp only [Trace.lmul]
  congr 1
  funext a
  congr 1
  funext b
  exact Int.mul_left_comm _ _ _

theorem charge_add (U V : Colour → Colour → Int) :
    charge f x y (fun a b => U a b + V a b) = charge f x y U + charge f x y V := by
  simp only [charge, Trace.pairs, Int.mul_add, Trace.add]

theorem charge_sub (U V : Colour → Colour → Int) :
    charge f x y (fun a b => U a b - V a b) = charge f x y U - charge f x y V := by
  simp only [charge, Trace.pairs, Int.mul_sub, Trace.sub]

theorem charge_point (i j : Colour) :
    charge f x y (fun a b => if a=i ∧ b=j then 1 else 0) = (comparison f x y i j : Int) := by
  let M := fun a b => (comparison f x y a b : Int)
  unfold charge Trace.pairs
  change _ = M i j
  rw [←Trace.delta i (fun a => M a j)]
  congr 1
  funext a
  by_cases h : a=i
  · subst a
    simp only [if_true, true_and]
    rw [←Trace.delta j (M i)]
    congr 1
    funext b
    simp [M,eq_comm]
    split <;> simp
  · simp [h,Ne.symm h, Trace.zero]

theorem charge_trace :
    charge f x y (fun a b => if a=b then 1 else 0) =
      (sumSix (fun u => comparison f x y u u) : Int) := by
  have cast (s : List Colour) (p : Colour → Nat) :
      ((s.map p).sum : Int) = Trace.total s (fun u => (p u : Int)) := by
    induction s <;> simp_all [Trace.total]
  unfold charge Trace.pairs sumSix
  rw [cast]
  congr 1
  funext a
  dsimp only
  rw [←Trace.delta a (fun b => (comparison f x y a b : Int))]
  congr 1
  funext b
  split <;> simp

theorem charge_diag (s : Int) :
    charge f x y (fun a b => s * (if a=b then 1 else 0)) =
      s * (sumSix (fun u => comparison f x y u u) : Int) := by
  rw [charge_scale, charge_trace]

theorem charge_delta (i j : Colour) (s : Int) (_ne : i ≠ j) :
    charge f x y (fun a b => s * ((if a=b then 1 else 0) +
      (if a=i ∧ b=j then 1 else 0) - (if a=j ∧ b=i then 1 else 0))) =
    s * ((sumSix (fun u => comparison f x y u u) : Int) +
      (comparison f x y i j : Int) - (comparison f x y j i : Int)) := by
  rw [charge_scale, charge_sub, charge_add, charge_trace, charge_point, charge_point]

end K23.Wedge
