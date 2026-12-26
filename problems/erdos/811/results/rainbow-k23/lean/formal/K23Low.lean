import K23Splits

namespace K23.Cut

private theorem six (f : Colour → Nat) :
    sumSix f = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + 0))))) := rfl

private theorem mono {f g : Colour → Nat} (h : ∀ i, f i ≤ g i) :
    sumSix f ≤ sumSix g := by
  rw [six, six]
  exact Nat.add_le_add (h 0) (Nat.add_le_add (h 1) (Nat.add_le_add (h 2)
    (Nat.add_le_add (h 3) (Nat.add_le_add (h 4) (Nat.add_le_add (h 5) (Nat.le_refl 0))))))

private theorem plus (f g : Colour → Nat) :
    sumSix (fun i => f i + g i) = sumSix f + sumSix g := by
  simp only [six]; omega

private theorem swap (f : Colour → Colour → Nat) :
    sumSix (fun i => sumSix (f i)) = sumSix (fun j => sumSix fun i => f i j) := by
  simp only [six]; ac_rfl

private theorem scale (S : Side) (t : Nat) :
    sumSix (fun i => if S i then t else 0) = card S * t := by
  have h : ∀ i, (if S i then t else 0) = (if S i then 1 else 0) * t := by
    intro i; split <;> simp
  unfold card
  simp only [six, h, Nat.add_mul, Nat.zero_mul]

theorem obstruction (M : Colour → Colour → Nat) (E : Rel) (S : Side) (t : Nat)
    (row : ∀ i, sumSix (M i) = t)
    (col : ∀ j, sumSix (fun i => M i j) = t)
    (edge : ∀ i j, i ≠ j → 0 < M i j → E i j)
    (more : card S < card (isolated E S)) :
    t ≤ sumSix (fun i => M i i) := by
  let F := fun i j => if S j then M i j else 0
  have upper : sumSix (fun i => sumSix (F i)) = card S * t := by
    rw [swap, ← scale]
    apply congrArg sumSix
    funext j
    unfold F
    cases S j <;> simp [col]
    rfl
  have per (i : Colour) : (if isolated E S i then t else 0) ≤ M i i + sumSix (F i) := by
    split
    next hi =>
      have hh := (Bool.and_eq_true_iff.mp hi).2
      have aux : ∀ j : Colour, E i j → S j := of_decide_eq_true hh
      have one : sumSix (fun j => if i = j then M i i else 0) = M i i := by
        simp only [six]
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp
      rw [← row i, ← one, ← plus]
      apply mono
      intro j
      by_cases he : i = j
      · simp [he]
      by_cases h : 0 < M i j
      · simp [F,aux j (edge i j he h)]
      omega
    next => omega
  have a := mono per
  rw [scale, plus, upper] at a
  have b := Nat.mul_le_mul_right t more
  rw [Nat.succ_mul] at b
  omega

theorem lowMask {n t : Nat} (f : Fin n → Fin n → Colour)
    (hf : Balanced n t f) (avoid : ¬ Rainbow f) {x y} (hne : x ≠ y)
    (low : sumSix (fun i => comparison f x y i i) < t) :
    ∃ s : Fin 64, card (side s) = 3 ∧ ∀ z, x ≠ z → y ≠ z → side s (f x z) = side s (f y z) := by
  classical
  let E : Rel := fun i j => decide (supported f x y i j)
  have edge (i j) (h : i ≠ j) (p : 0 < comparison f x y i j) : E i j :=
    decide_eq_true ⟨h,Or.inl p⟩
  have sym : ∀ i j, E i j = E j i := by
    intro i j
    apply Bool.eq_iff_iff.mpr
    simp [E,supported,ne_comm,or_comm]
  have H := exhaustive E (by intro i; simp [E,supported]) sym
  simp only [check, Bool.or_eq_true, List.any_eq_true] at H
  rcases H with ((⟨⟨a,b,c,d,e,g⟩,_,m⟩ | ⟨s,_,m⟩) | ⟨s,_,m⟩)
  · simp [matchTest,E] at m
    exact False.elim (noPerfectMatching f x y hne avoid
      ⟨a,b,c,d,e,g,m.1.1.1,m.1.1.2,m.1.2,by simpa using m.2⟩)
  · obtain ⟨hc,hs⟩ := of_decide_eq_true m
    refine ⟨s,hc,?_⟩
    intro z hx hy
    by_cases eq : f x z = f y z
    · rw [eq]
    apply hs
    apply edge _ _ eq
    have hr := (rawCount_pos f x y (f x z) (f y z)).mpr ⟨z,hx,hy,rfl,rfl⟩
    unfold comparison
    omega
  · exact False.elim (Nat.not_le_of_gt low (obstruction _ E (side s) t
      (comparison_row f x y hne hf) (comparison_col f x y hne hf) edge (of_decide_eq_true m)))
end K23.Cut
