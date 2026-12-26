import K23Support
import K23Marked
import K23Transfer
import K23Energy

/-! The global degree-six argument, parameterized by the local estimates
    of section 9. All scores use scaled integers. -/
namespace K23.DegreeSix

abbrev V := Fin 37
abbrev Weight := V → V → Int
abbrev Coloring := V → V → Colour
def count (f : Coloring) (x y : V) : Nat := sumSix fun i => comparison f x y i i

theorem count_pos (f : Coloring) (x y : V) : 0 < count f x y := by
  unfold count
  rw [comparison_trace]
  omega

theorem count_sym (f : Coloring) (hf : Balanced 37 6 f) (x y : V) :
    count f x y = count f y x := by
  unfold count
  simp only [comparison_swap f x y hf]

theorem sameEntries {n : Nat} (f : Fin n → Fin n → Colour) (x y : Fin n) (i j : Colour) :
    Trace.comparison f x y i j = ↑(comparison f x y i j) := by
  unfold Trace.comparison Trace.augmented comparison
  have loop : (if f x y = i ∧ f x y = j then (1 : Int) else 0) =
      ↑(if f x y = i ∧ i = j then (1 : Nat) else 0) := by
    by_cases h : f x y = i
    · subst i; split <;> rfl
    · simp [h]
  rw [loop, Int.natCast_add]
  congr 1
  unfold Trace.raw rawCount Trace.total
  induction List.finRange n with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, Int.natCast_add, ih]
    unfold Trace.edge
    by_cases hx : x = z <;> by_cases hy : y = z <;>
      by_cases hi : f x z = i <;> by_cases hj : f y z = j <;>
      simp [hx,hy,hi,hj,ne_comm,Int.add_comm]

def residual (f : Coloring) (x y : V) : Int :=
  if count f x y ≤ 5 then ↑(peak (count f x y)) else 0

def heavy (f : Coloring) (x y : V) : Int := if count f x y ≤ 4 then ↑P else 0
def high (f : Coloring) (x y : V) : Int := if count f x y ≥ 6 then ↑P else 0

theorem pointwise (f : Coloring) (x y : V) :
    residual f x y + residual f x y + high f x y ≤ (P : Int) + heavy f x y := by
  have hp := count_pos f x y
  unfold residual heavy high
  by_cases h : count f x y ≤ 4
  · have h' := scores.1 ⟨count f x y - 1,by omega⟩
    simp only [Nat.sub_add_cancel hp] at h'
    simp only [if_pos h, if_pos (show count f x y ≤ 5 by omega),
      if_neg (show ¬count f x y ≥ 6 by omega)]
    omega
  · have := scores.2
    by_cases e : count f x y = 5
    · rw [e]; simp only [if_pos (show 5 ≤ 5 by decide),if_neg (show ¬ 5 ≥ 6 by decide),
        if_neg (show ¬ 5 ≤ 4 by decide)]; omega
    · simp [h, show ¬ count f x y ≤ 5 by omega, show count f x y ≥ 6 by omega]

def Triangle (f : Coloring) : Prop :=
  ∀ x y z, x ≠ z → x ≠ y → z ≠ y → count f x y ≤ 4 → count f z y ≤ 4 →
    count f x z ≥ 6

theorem scoreSum (f : Coloring) (hf : Balanced 37 6 f) (tri : Triangle f) :
    72 * Trace.off (residual f) ≤ 37*36*37*(P : Int) := by
  have h := Paths.transfer P (heavy f) (high f)
    (by intro x y; unfold heavy; rw [count_sym f hf x y])
    (by intros; unfold heavy; split <;> omega)
    (by intros; unfold heavy; split <;> omega)
    (by intros; unfold high; split <;> omega)
    (by
      intro x y z xz xy zy
      have := tri x y z xz xy zy
      unfold heavy high
      split <;> split <;> split <;> omega)
  have p := Paths.off_le (F := fun x y => residual f x y + residual f x y + high f x y)
    (C := fun x y => (P : Int) + heavy f x y) (fun x y _ => pointwise f x y)
  rw [Trace.off_add, Trace.off_add, Trace.off_add, Trace.off_const] at p
  omega

def small (f : Coloring) (j : Nat) (x y : V) : Bool :=
  decide (x ≠ y ∧ count f x y ≤ j)

def skew (a b : Nat) := (a-b)+(b-a)

def mark (f : Coloring) (j : Nat) (x y : V) : Bool :=
  small f j x y && decide (∀ i l : Colour,
    count f x y + skew (comparison f x y i l) (comparison f x y l i) < 6-j)

def cap (f : Coloring) : Prop :=
  ∀ j, 1 ≤ j → j ≤ 2 → ∀ x y, mark f j x y →
    Paths.degree (List.finRange 37) (small f j) x +
    Paths.degree (List.finRange 37) (small f j) y ≤ 8

def indicator (E : V → V → Bool) (x y : V) : Int := if E x y then 1 else 0

def markedScore (f : Coloring) (j : Nat) (x y : V) :=
  8 * indicator (small f j) x y + 29 * indicator (mark f j) x y

def marks (f : Coloring) (x y : V) :=
  21285 * markedScore f 1 x y + 15516 * markedScore f 2 x y

private theorem edgeSum (E : V → V → Bool) (ne : ∀ x y, E x y → x ≠ y) :
    Trace.off (indicator E) =
    ↑(Paths.total (List.finRange 37) (Paths.degree (List.finRange 37) E)) := by
  have h := Paths.count_steps (fun (_ _ : V) => 0) E ne
  rw [Trace.off_const] at h
  simp [indicator] at h ⊢
  exact h.symm

theorem markedEstimate (f : Coloring) (hf : Balanced 37 6 f) (tri : Triangle f)
    (size : cap f) : 72 * Trace.off (marks f) ≤ 37*36*37*(170280+124128) := by
  have layer (j : Nat) (hj : 1 ≤ j) (hj' : j ≤ 2) :
      Trace.off (markedScore f j) ≤ 4*37^2 := by
    have es (x y) : small f j x y = small f j y x := by
      simp only [small, count_sym f hf x y, ne_comm (a:=x) (b:=y)]
    have ms (x y) : mark f j x y = mark f j y x := by
      simp only [mark, es x y, count_sym f hf x y, comparison_swap f x y hf]
      simp [skew,Nat.add_comm]
    have sub (x y) (h : mark f j x y) : small f j x y := (Bool.and_eq_true_iff.mp h).1
    have ne (x y) (h : small f j x y) : x ≠ y := (of_decide_eq_true h).1
    have free : ∀ x y z, small f j x y → small f j x z → small f j y z → False := by
      intro x y z xy xz yz
      rw [es y z] at yz
      simp only [small,decide_eq_true_eq] at xy xz yz
      have := tri x y z xz.1 xy.1 yz.1 (by omega) (by omega)
      omega
    have h := Paths.markedGraph (List.finRange 37) (by simp) _ _ es ms sub free (size j hj hj')
    unfold markedScore
    rw [Trace.off_add,Trace.off_scale,Trace.off_scale,edgeSum _ ne,
        edgeSum _ (fun x y h => ne x y (sub x y h))]
    omega
  have l := layer 1 (by decide) (by decide)
  have r := layer 2 (by decide) (by decide)
  unfold marks
  rw [Trace.off_add,Trace.off_scale,Trace.off_scale]
  omega

end K23.DegreeSix
