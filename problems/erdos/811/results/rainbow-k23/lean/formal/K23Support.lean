import K23

/-! The augmented comparison of two distinct poles, in integer units. -/
namespace K23
-- Lean 4.19 labels grind experimental. All proofs here use kernel-checked terms.
set_option grind.warning false
variable {n t : Nat} (f : Fin n → Fin n → Colour) (x y : Fin n)

def rawCount (i j : Colour) : Nat :=
  (List.finRange n).countP fun z => decide (x ≠ z ∧ y ≠ z ∧ f x z = i ∧ f y z = j)

def comparison (i j : Colour) : Nat :=
  rawCount f x y i j + if f x y = i ∧ i = j then 1 else 0

def supported (i j : Colour) : Prop :=
  i ≠ j ∧ (0 < comparison f x y i j ∨ 0 < comparison f x y j i)

theorem rawCount_pos (i j : Colour) :
    0 < rawCount f x y i j ↔
    ∃ z, x ≠ z ∧ y ≠ z ∧ f x z = i ∧ f y z = j := by
  simp [rawCount, List.countP_eq_length_filter, List.length_filter_pos_iff,
    List.finRange, List.mem_ofFn]

theorem witness {i j : Colour} (h : supported f x y i j) :
    ∃ z, x ≠ z ∧ y ≠ z ∧
      ((f x z = i ∧ f y z = j) ∨ (f x z = j ∧ f y z = i)) := by
  obtain ⟨hne,h⟩ := h
  simp [comparison, hne, Ne.symm hne, rawCount_pos] at h
  rcases h with ⟨z,hx,hy,hij⟩|⟨z,hx,hy,hji⟩
  · exact ⟨z,hx,hy,.inl hij⟩
  · exact ⟨z,hx,hy,.inr hji⟩

def PerfectMatching (E : Colour → Colour → Prop) : Prop :=
  ∃ a b c d e g, E a b ∧ E c d ∧ E e g ∧ [a,b,c,d,e,g].Nodup ∧
    ∀ i : Colour, i ∈ [a,b,c,d,e,g]

theorem noPerfectMatching (hne : x ≠ y) (avoid : ¬ Rainbow f) :
    ¬ PerfectMatching (supported f x y) := by
  rintro ⟨a,b,c,d,e,g,hab,hcd,heg,hD,hall⟩
  obtain ⟨p,xp,yp,hp⟩ := witness f x y hab
  obtain ⟨q,xq,yq,hq⟩ := witness f x y hcd
  obtain ⟨r,xr,yr,hr⟩ := witness f x y heg
  apply avoid
  refine ⟨x,y,p,q,r,?_,?_⟩
  · simp at hD ⊢
    grind
  · intro i
    specialize hall i
    simp at hall ⊢
    grind

theorem comparison_swap (hf : Balanced n t f) (i j : Colour) :
    comparison f x y i j = comparison f y x j i := by
  unfold comparison rawCount
  rw [hf.1 y x]
  congr 1
  · congr 1
    funext z
    simp only [decide_eq_decide]
    grind
  · grind

def sumSix (v : Colour → Nat) := ((List.finRange 6).map v).sum

private theorem sum_add (p q : Colour → Nat) :
    sumSix (fun i => p i + q i) = sumSix p + sumSix q := by
  unfold sumSix
  induction List.finRange 6 with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem pointMass (a : Colour) :
    sumSix (fun i => if a = i then 1 else 0) = 1 := by
  revert a
  decide

private theorem partition {α : Type} (L : List α) (p : α → Bool) (c : α → Colour) :
    sumSix (fun i => L.countP fun z => p z && c z == i) = L.countP p := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.countP_cons]
    rw [sum_add, ih]
    cases h : p a
    · rfl
    · simp [pointMass]

private theorem count_one (m : Nat) (a : Fin m) :
    (List.finRange m).countP (fun z => decide (a = z)) = 1 := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    rw [List.finRange_succ, List.countP_cons, List.countP_map]
    cases a using Fin.cases with
    | zero => simp [Function.comp_def,List.countP_eq_zero]; intro a _; exact Ne.symm (Fin.succ_ne_zero a)
    | succ b => simpa [Function.comp_def] using ih b

private theorem restore (p : Fin n → Bool) :
    (List.finRange n).countP (fun z => p z && decide (y ≠ z)) +
      (if p y then 1 else 0) = (List.finRange n).countP p := by
  suffices ∀ l : List (Fin n), l.countP (fun z => p z && decide (y ≠ z)) +
      (if p y then l.countP (fun z => decide (y = z)) else 0) = l.countP p by
    simpa [count_one] using this (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons z zs ih =>
    simp only [List.countP_cons]
    by_cases yz : y = z
    · subst z; cases h : p y <;> simp [h] at ih ⊢ <;> omega
    · simp [yz] at ih ⊢; omega

theorem comparison_row (hne : x ≠ y) (hf : Balanced n t f) (i : Colour) :
    sumSix (comparison f x y i) = t := by
  let p := fun z => z != x && f x z == i
  have eq : ∀ j, rawCount f x y i j =
      (List.finRange n).countP (fun z => (p z && decide (y ≠ z)) && f y z == j) := by
    intro j
    unfold rawCount
    congr 1
    funext z
    apply Bool.eq_iff_iff.mpr; simp [p]
    grind
  unfold comparison
  simp only [eq]
  rw [sum_add,partition]
  have loop : sumSix (fun j => if f x y = i ∧ i = j then 1 else 0) =
      (if p y then 1 else 0) := by
    by_cases h : f x y = i
    · simp [h,p, Ne.symm hne, pointMass]
    · simp [h,p]; rfl
  rw [loop, restore,List.countP_eq_length_filter]
  exact hf.2 x i

theorem comparison_col (hne : x ≠ y) (hf : Balanced n t f) (j : Colour) :
    sumSix (fun i => comparison f x y i j) = t := by
  simp only [comparison_swap f x y hf]
  exact comparison_row f y x (Ne.symm hne) hf j

theorem comparison_trace :
    sumSix (fun i => comparison f x y i i) =
      (List.finRange n).countP (fun z => decide (x ≠ z ∧ y ≠ z ∧ f x z = f y z)) + 1 := by
  let p := fun z => decide (x ≠ z ∧ y ≠ z ∧ f x z = f y z)
  have eq : ∀ i, rawCount f x y i i =
      (List.finRange n).countP (fun z => p z && f x z == i) := by
    intro i
    unfold rawCount
    congr 1
    funext z
    apply Bool.eq_iff_iff.mpr; simp [p]
    grind
  simp only [comparison,eq,and_true,sum_add,partition,pointMass]; rfl

end K23
