import K23Low

namespace K23.Cut

variable {n t : Nat} (f : Fin n → Fin n → Colour)

def Twins (s : Fin 64) (x y : Fin n) : Prop :=
  ∀ z, x ≠ z → y ≠ z → side s (f x z) = side s (f y z)

theorem twinsEquivalence (hf : Balanced n t f) (s : Fin 64) : Equivalence (Twins f s) := by
  refine ⟨fun x z _ _ => rfl, fun h z a b => (h z b a).symm, ?_⟩
  intro x y z h g v hv zv
  by_cases xz : x = z
  · rw [xz]
  by_cases yv : y = v
  · subst v
    rw [hf.1 z y, ← h z xz (Ne.symm zv), hf.1 x z, ← g x (Ne.symm hv) (Ne.symm xz), hf.1 y x]
  exact (h v hv yv).trans (g v yv zv)

def SamePartition (a b : Fin 64) :=
  ∀ i j, side a i = side a j ↔ side b i = side b j

private def cellTest (a b : Fin 64) : Bool :=
  decide (card (side a) ≠ 3) || decide (card (side b) ≠ 3) || decide (
    (∀ i j : Colour, side a i = side a j ↔ side b i = side b j) ∨
    (List.finRange 6).any (fun i => decide (∀ j : Colour, side a i = side a j → side b i = side b j → i = j)) = true)

private theorem cells :
    ((List.finRange 64).all fun a => (List.finRange 64).all (cellTest a)) = true := by
  native_decide

theorem unique {x y : Fin n} (hf : Balanced n t f) (xy : x ≠ y)
    (low : sumSix (fun i => comparison f x y i i) < t)
    {a b : Fin 64} (ca : card (side a) = 3) (cb : card (side b) = 3)
    (ha : Twins f a x y) (hb : Twins f b x y) : SamePartition a b := by
  have mem (m : Nat) (a : Fin m) : a ∈ List.finRange m := by simp [List.finRange,List.mem_ofFn]
  have test : cellTest a b = true :=
    List.all_eq_true.mp (List.all_eq_true.mp cells a (mem _ a)) b (mem _ b)
  simp only [cellTest, ca,cb, ne_eq, not_true_eq_false,decide_false, Bool.false_or,decide_eq_true_eq,List.any_eq_true] at test
  rcases test with same | ⟨i,_,hi⟩
  · exact same
  have h : ∀ j, comparison f x y i j ≤ comparison f x y j j := by
    intro j
    by_cases eq : i = j
    · exact Nat.le_of_eq (by rw [eq])
    have none : ¬ 0 < rawCount f x y i j := by
      rw [rawCount_pos]
      rintro ⟨z,hx,hy,rfl,rfl⟩
      exact eq (hi _ (ha z hx hy) (hb z hx hy))
    simp [comparison,eq,Nat.eq_zero_of_not_pos none]
  have bound : sumSix (comparison f x y i) ≤ sumSix (fun j => comparison f x y j j) := by
    unfold sumSix
    induction List.finRange 6 with
    | nil => exact Nat.le_refl _
    | cons j js ih => exact Nat.add_le_add (h j) ih
  rw [comparison_row f x y xy hf] at bound
  exact False.elim (Nat.not_le_of_gt low bound)

theorem lowSplit (hf : Balanced n t f) (avoid : ¬ Rainbow f) {x y} (hne : x ≠ y)
    (low : sumSix (fun i => comparison f x y i i) < t) :
    ∃ a, card (side a) = 3 ∧ Twins f a x y ∧
      ∀ b, card (side b) = 3 → Twins f b x y → SamePartition a b := by
  obtain ⟨a,ca,ha⟩ := lowMask f hf avoid hne low
  exact ⟨a, ca, ha, fun _ cb hb => unique f hf hne low ca cb ha hb⟩

end K23.Cut
