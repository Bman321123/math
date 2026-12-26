import Std

/-! Length-two path count, with arbitrary finite vertex lists.
The common multiple D clears all positive degrees, so no division by
a possibly zero degree is needed in a summation. -/
namespace K23.Paths
variable {α : Type}

def total (v : List α) (f : α → Nat) := (v.map f).sum

theorem mono (v : List α) {f g : α → Nat} (h : ∀ x ∈ v, f x ≤ g x) :
    total v f ≤ total v g := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [total, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem add (v : List α) (f g : α → Nat) :
    total v (fun x => f x + g x) = total v f + total v g := by
  induction v with
  | nil => rfl
  | cons a l ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

theorem mul (v : List α) (a : Nat) (f : α → Nat) :
    total v (fun x => a * f x) = a * total v f := by
  induction v with
  | nil => simp [total]
  | cons b l ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at *
    rw [ih]

private theorem zero (v : List α) : total v (fun _ => 0) = 0 := by
  induction v <;> simp_all [total]

theorem transpose (v w : List α) (f : α → α → Nat) :
    total v (fun x => total w (f x)) = total w (fun y => total v (fun x => f x y)) := by
  induction v with
  | nil => simp [show ∀ f : α → Nat, total [] f = 0 from fun _ => rfl, zero]
  | cons a l ih =>
    have cons (g : α → Nat) : total (a::l) g = g a + total l g := rfl
    simp only [cons, add, ih]

private theorem denom (v : List α) (d : α → Nat) :
    ∃ D : Nat, 0 < D ∧ ∀ x ∈ v, 0 < d x → d x ∣ D := by
  induction v with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons a l ih =>
    obtain ⟨D,hD,h⟩ := ih
    refine ⟨max 1 (d a) * D, Nat.mul_pos (by omega) hD, ?_⟩
    intro x hx hd
    rcases List.mem_cons.mp hx with rfl|hx
    · rw [Nat.max_eq_right hd]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (h x hx hd) (Nat.dvd_mul_left _ _)

private theorem compare {a b D : Nat} (ha : a ∣ D) (hb : b ∣ D)
    (hp : 0 < a) (hq : 0 < b) : 2*D ≤ b*(D/a)+a*(D/b) := by
  have aux (m n : Nat) (hm : m ∣ D) (hn : n ∣ D) (l : m ≤ n) (p : 0 < m) :
      2*D ≤ n*(D/m)+m*(D/n) := by
    have r : D/n ≤ D/m := Nat.le_of_mul_le_mul_left (by
      rw [Nat.mul_div_cancel' hm]; exact Nat.le_trans (Nat.mul_le_mul_right _ l) (Nat.le_of_eq (Nat.mul_div_cancel' hn))
      ) p
    have t := Nat.mul_le_mul_right (D/m) l
    rw [Nat.mul_div_cancel' hm] at t
    have s := Nat.mul_le_mul_right (n-m) r
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm (D/m) m, Nat.mul_comm (D/n) n, Nat.mul_div_cancel' hm, Nat.mul_div_cancel' hn, Nat.mul_comm (D/m) n, Nat.mul_comm (D/n) m] at s
    omega
  rcases Nat.le_total a b with h|h
  · exact aux a b ha hb h hp
  · rw [Nat.add_comm]; exact aux b a hb ha h hq

def degree (v : List α) (E : α → α → Bool) (x : α) :=
  total v fun y => if E x y then 1 else 0

def common [DecidableEq α] (v : List α) (E : α → α → Bool) (x z : α) :=
  decide (x ≠ z) && v.any fun y => E x y && E z y


theorem positive {v : List α} {E : α → α → Bool} {x y : α}
    (hy : y ∈ v) (h : E x y) : 0 < degree v E x := by
  induction v with
  | nil => simp at hy
  | cons a l ih =>
    change 0 < (if E x a then 1 else 0) + degree l E x
    rcases List.mem_cons.mp hy with rfl|hy
    · simp [h]; omega
    · have := ih hy; omega

private theorem diag [DecidableEq α] {v : List α} (hv : v.Nodup) (x : α) :
    total v (fun y => if x = y then 1 else 0) ≤ 1 := by
  induction v with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hv
    change (if x = a then 1 else 0) + total l _ ≤ 1
    by_cases h : x = a
    · subst a
      have hz : total l (fun y => if x = y then 1 else 0) ≤ total l (fun _ => 0) := by
        apply mono
        intro y hy
        simp [show x ≠ y from fun e => hn (e.symm ▸ hy)]
      rw [zero] at hz
      simp [Nat.eq_zero_of_le_zero hz]
    · simp [h, ih hl]

private theorem cover [DecidableEq α] {v : List α} {E : α → α → Bool}
    (hv : v.Nodup) (sym : ∀ x y, E x y = E y x)
    {x y : α} (hy : y ∈ v) (h : E x y) :
    degree v E y ≤ degree v (common v E) x + 1 := by
  have h1 := diag hv x
  unfold degree
  refine Nat.le_trans ?_ (Nat.add_le_add_left h1 _)
  rw [← add]
  apply mono
  intro z _
  by_cases e : x = z
  · simp [e]; split <;> omega
  by_cases hz : E y z
  · have hc : common v E x z := by
      simp only [common, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
      exact ⟨e,y,hy,h,(sym y z) ▸ hz⟩
    simp [hc,hz,e]
  · simp [hz]


/-- If each vertex can pay for every single neighbour's degree, its
    capacity summed over all vertices pays for the sum of degrees. -/
theorem capacity {v : List α} (E : α → α → Bool)
    (sym : ∀ x y, E x y = E y x) (p : α → Nat)
    (bound : ∀ x y, x ∈ v → y ∈ v → E x y → degree v E y ≤ p x) :
    total v (degree v E) ≤ total v p := by
  let d := degree v E
  obtain ⟨D,hD,hd⟩ := denom v d
  let f := fun x y => if E x y then (p x) * (D / d x) else 0
  let s := total v (fun x => total v (f x))
  have rows : s ≤ D * (total v p) := by
    rw [← mul]
    apply mono
    intro x hx
    let w := (p x) * (D / d x)
    have eq : f x = fun y => w * (if E x y then 1 else 0) := by
      funext y; unfold f w; split <;> simp
    simp only [eq, mul]
    change w * d x ≤ D * (p x)
    by_cases h0 : 0 < d x
    · unfold w
      rw [Nat.mul_assoc, Nat.mul_comm (D / d x), Nat.mul_div_cancel' (hd x hx h0), Nat.mul_comm]
      exact Nat.le_refl _
    · rw [show d x = 0 by omega, Nat.mul_zero]; omega
  have cols : 2 * D * total v d ≤ s + s := by
    have tr : s = total v (fun y => total v (fun x => f x y)) := transpose v v f
    conv => rhs; arg 2; rw [tr]
    unfold s
    rw [← add, ← mul]
    apply mono
    intro x hx
    unfold d degree
    rw [← mul, ← add]
    apply mono
    intro y hy
    by_cases h : E x y
    · have h' : E y x := (sym x y) ▸ h
      simp only [f, h, h', if_true, Nat.mul_one]
      have dx : 0 < d x := positive hy h
      have dy : 0 < d y := positive hx h'
      exact Nat.le_trans (compare (hd x hx dx) (hd y hy dy) dx dy)
        (Nat.add_le_add (Nat.mul_le_mul_right _ (bound x y hx hy h))
          (Nat.mul_le_mul_right _ (bound y x hy hx h')))
    · simp [h]
  apply Nat.le_of_mul_le_mul_left (c := D) _ hD
  change D * total v d ≤ D * (total v p)
  rw [Nat.mul_assoc] at cols
  omega

theorem count [DecidableEq α] {v : List α} (hv : v.Nodup)
    (E : α → α → Bool) (sym : ∀ x y, E x y = E y x) :
    total v (degree v E) ≤ total v (degree v (common v E)) + v.length := by
  have h : v.length = total v (fun _ => 1) := by
    clear hv
    induction v <;> simp_all [total, Nat.add_comm]
  rw [h, ← add]
  exact capacity E sym _ (fun _ _ _ hy h => cover hv sym hy h)

private theorem nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨by simp [Fin.succ_ne_zero], ?_⟩
    exact List.Pairwise.map Fin.succ (fun _ _ h e => h (Fin.succ_inj.mp e)) ih

theorem path_count {n : Nat} (E : Fin n → Fin n → Bool)
    (sym : ∀ x y, E x y = E y x) :
    total (List.finRange n) (degree (List.finRange n) E) ≤
    total (List.finRange n) (degree (List.finRange n) (common (List.finRange n) E)) + n := by
  simpa using count (nodup n) E sym

end K23.Paths
