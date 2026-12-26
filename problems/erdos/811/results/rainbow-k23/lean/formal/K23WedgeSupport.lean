import K23Splits

/-! Every comparison support without a perfect matching fits one of 91
reflexive symmetric containers. This enumeration also allows the augmented loop. -/
namespace K23.Wedge
open Cut

abbrev Container := Cut.Rel

private def masks (m : Nat) : List (Fin 64) :=
  (List.finRange 64).filter fun s => card (side s) == m

def containers : List Container :=
  (((masks 3).filter fun s => side s 0).map fun s i j => side s i == side s j) ++
  ([0,1,2] : List Nat).flatMap fun r =>
    (masks r).flatMap fun b =>
      ((masks (2^r)).filter fun s => b.val &&& s.val == 0).map fun s i j =>
        i == j || side b i || side b j || (!side s i && !side s j)

def valid (R : Container) : Bool :=
  decide (∀ i j : Colour, R i i = true ∧ R i j = R j i)

theorem container_checks : containers.length = 91 ∧ containers.all valid = true := by
  native_decide

theorem properties {R : Container} (h : R ∈ containers) (i j : Colour) :
    R i i = true ∧ R i j = R j i := by
  have hv : valid R = true := List.all_eq_true.mp container_checks.2 R h
  unfold valid at hv
  exact of_decide_eq_true hv i j

private def check (E : Rel) : Bool :=
  picks.any (matchTest E) ||
  containers.any (fun R => decide (∀ i j : Colour, E i j → R i j))

private theorem allTables : ∀ a b c d e f g h i j k l m n o,
    check (table a b c d e f g h i j k l m n o) = true := by native_decide

theorem exhaustive (E : Rel) (refl : ∀ i, E i i = false) (sym : ∀ i j, E i j = E j i) :
    check E = true := by
  have eq : E = table (E 0 1) (E 0 2) (E 0 3) (E 0 4) (E 0 5) (E 1 2) (E 1 3)
      (E 1 4) (E 1 5) (E 2 3) (E 2 4) (E 2 5) (E 3 4) (E 3 5) (E 4 5) := by
    funext x y
    match x,y with
    | 0, 0 => exact refl 0
    | 0, 1 => rfl
    | 0, 2 => rfl
    | 0, 3 => rfl
    | 0, 4 => rfl
    | 0, 5 => rfl
    | 1, 0 => exact sym 1 0
    | 1, 1 => exact refl 1
    | 1, 2 => rfl
    | 1, 3 => rfl
    | 1, 4 => rfl
    | 1, 5 => rfl
    | 2, 0 => exact sym 2 0
    | 2, 1 => exact sym 2 1
    | 2, 2 => exact refl 2
    | 2, 3 => rfl
    | 2, 4 => rfl
    | 2, 5 => rfl
    | 3, 0 => exact sym 3 0
    | 3, 1 => exact sym 3 1
    | 3, 2 => exact sym 3 2
    | 3, 3 => exact refl 3
    | 3, 4 => rfl
    | 3, 5 => rfl
    | 4, 0 => exact sym 4 0
    | 4, 1 => exact sym 4 1
    | 4, 2 => exact sym 4 2
    | 4, 3 => exact sym 4 3
    | 4, 4 => exact refl 4
    | 4, 5 => rfl
    | 5, 0 => exact sym 5 0
    | 5, 1 => exact sym 5 1
    | 5, 2 => exact sym 5 2
    | 5, 3 => exact sym 5 3
    | 5, 4 => exact sym 5 4
    | 5, 5 => exact refl 5
  rw [eq]
  apply allTables

theorem contained {n t : Nat} (f : Fin n → Fin n → Colour) (_hf : Balanced n t f)
    (avoid : ¬ Rainbow f) (y z : Fin n) (yz : y ≠ z) :
    ∃ R ∈ containers, ∀ w, y ≠ w → z ≠ w → R (f y w) (f z w) = true := by
  classical
  let E : Rel := fun i j => decide (supported f y z i j)
  have sym : ∀ i j, E i j = E j i := by
    intro i j
    apply Bool.eq_iff_iff.mpr
    simp [E,supported,ne_comm,or_comm]
  have H := exhaustive E (by intro i; simp [E,supported]) sym
  simp only [check, Bool.or_eq_true, List.any_eq_true] at H
  rcases H with (⟨⟨a,b,c,d,e,g⟩,_,m⟩ | ⟨R,hR,m⟩)
  · simp [matchTest,E] at m
    exact False.elim (noPerfectMatching f y z yz avoid
      ⟨a,b,c,d,e,g,m.1.1.1,m.1.1.2,m.1.2,by simpa using m.2⟩)
  · refine ⟨R,hR,?_⟩
    intro w yw zw
    by_cases eq : f y w = f z w
    · rw [eq]
      exact (properties hR _ 0).1
    have hr := (rawCount_pos f y z (f y w) (f z w)).mpr ⟨w,yw,zw,rfl,rfl⟩
    apply of_decide_eq_true m
    exact decide_eq_true ⟨eq,.inl (by unfold comparison; omega)⟩

end K23.Wedge
