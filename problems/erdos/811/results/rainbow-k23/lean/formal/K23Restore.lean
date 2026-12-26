import K23Local

namespace K23.DegreeSix
open Helly

structure Good (f : Coloring) (x y : V) (j w : Nat) : Prop where
  bound : w ≤ 18
  edge : 0 < w → small f j x y
  large : 9 < w → mark f j x y
  shape : 0 < w → (∃ i l, active f j x y i l) →
    ∃ t, valid t ∧ (∃ s ∈ Triangle.sides, Cut.Twins f s x y ∧ aligned s t) ∧
      (∀ i l, active f j x y i l → arc t i l) ∧
      (∀ i l, arc t i l → w ≤ 2 * comparison f x y i l)

private theorem alignTest : (Triangle.sides.all fun s =>
    decide (∀ a b c : Colour, valid (a,b,c) = true →
      (∀ i l, Cut.side s i = Cut.side s l → uses (a,b,c) i = uses (a,b,c) l) →
      ((∀ i, uses (a,b,c) i = Cut.side s i) ∨ (∀ i, uses (a,b,c) i = !(Cut.side s i))))) = true := by
  native_decide

private theorem triTest : (triples.all fun t => valid t &&
    decide (∀ i l, Cut.side 7 i = Cut.side 7 l → uses t i = uses t l)) = true := by
  native_decide

variable {p : Colour → Colour} {f : Coloring} {x y : V} {s : Triangle.Mask}

theorem universal (sur : Wedge.onto p) (P : Colour → Colour → Prop) :
    (∀ i l, P i l) ↔ ∀ i l, P (p i) (p l) := by
  refine ⟨fun h i l => h _ _,fun h i l => ?_⟩
  obtain ⟨a,rfl⟩ := Wedge.preimage sur i
  obtain ⟨b,rfl⟩ := Wedge.preimage sur l
  exact h a b

theorem quiet_eq (f : Coloring) (x y : V) (ii : Wedge.inj p) (sur : Wedge.onto p) (k j : Nat) :
    quiet (comparison (Wedge.recolour f p) x y) k j = quiet (comparison f x y) k j := by
  apply Bool.eq_iff_iff.mpr
  simp only [quiet,decide_eq_true_eq]
  rw [universal sur (fun i l => k + skew (comparison (Wedge.recolour f p) x y i l)
    (comparison (Wedge.recolour f p) x y l i) < 6-j)]
  simp only [Wedge.comp f p ii]

theorem cheap_eq (f : Coloring) (x y : V) (ii : Wedge.inj p) (sur : Wedge.onto p) (b : Nat) :
    cheap (comparison (Wedge.recolour f p) x y) b = cheap (comparison f x y) b := by
  apply Bool.eq_iff_iff.mpr
  simp only [cheap,decide_eq_true_eq]
  rw [universal sur (fun i l => i ≠ l → comparison (Wedge.recolour f p) x y i l ≤ b)]
  simp only [Ne,Wedge.eq ii,Wedge.comp f p ii]

theorem restore {j w : Nat} (xy : x ≠ y) (hs : s ∈ Triangle.sides) (tw : Cut.Twins f s x y)
    (ii : Wedge.inj p) (sur : Wedge.onto p) (send : Wedge.sends p s 7)
    (h : legal (comparison (Wedge.recolour f p) x y) (count f x y) j w) :
    Good f x y j w := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,
    quiet_eq f x y ii sur,List.any_eq_true] at h
  obtain ⟨⟨bd,sm,lg⟩,h⟩ := h
  refine ⟨bd,fun hw => decide_eq_true ⟨xy,sm hw⟩,fun hw =>
    (Bool.and_eq_true _ _).mpr ⟨decide_eq_true ⟨xy,sm (by omega)⟩,lg hw⟩,?_⟩
  rintro hw ⟨i,l,act⟩
  rcases h with ((h|q)|⟨⟨a,b,c⟩,ht,fit,bo⟩)
  · omega
  · have z := of_decide_eq_true q i l
    unfold active at act
    unfold skew at z
    omega
  obtain ⟨a,rfl⟩ := Wedge.preimage sur a
  obtain ⟨b,rfl⟩ := Wedge.preimage sur b
  obtain ⟨c,rfl⟩ := Wedge.preimage sur c
  have ht' := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp triTest _ ht)
  have va : valid (a,b,c) := by simpa [valid,Wedge.eq ii] using ht'.1
  have ar (r d) : arc (p a,p b,p c) (p r) (p d) = true ↔ arc (a,b,c) r d = true := by
    simp [arc,Wedge.eq ii]
  refine ⟨(a,b,c),va,⟨s,hs,tw,?_⟩,?_,?_⟩
  · apply of_decide_eq_true (List.all_eq_true.mp alignTest s hs) a b c va
    intro r d he
    have z := of_decide_eq_true ht'.2 (p r) (p d) (of_decide_eq_true send r d he)
    apply Bool.eq_iff_iff.mpr
    simpa [uses,Wedge.eq ii] using (Bool.eq_iff_iff.mp z)
  · intro r d ha
    apply (ar r d).mp
    apply of_decide_eq_true fit (p r) (p d)
    rw [Wedge.comp f p ii,Wedge.comp f p ii]
    exact (show 6 + comparison f x y d r ≤
      count f x y + j + comparison f x y r d from ha)
  · intro r d ha
    simpa only [Wedge.comp f p ii] using bo (p r) (p d) ((ar r d).mpr ha)

end K23.DegreeSix
