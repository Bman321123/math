import K23Triangle
namespace K23.Wedge
open Cut Triangle

-- Index candidate maps by the six base-six digits of a natural number.
def candidate (m : Nat) (i : Colour) : Colour :=
  ⟨(m / 6^i.val) % 6, by omega⟩

def inj (p : Colour → Colour) := ∀ i j, p i = p j → i = j
def onto (p : Colour → Colour) := ∀ i, Trace.palette.any (fun j => p j == i) = true

def perms := ((List.range (6^6)).map candidate).filter fun p =>
  decide (∀ i j, p i = p j → i = j) && decide (∀ i, Trace.palette.any (fun j => p j == i) = true)

def sends (p : Colour → Colour) (s t : Mask) : Bool :=
  decide (∀ i j, side s i = side s j → side t (p i) = side t (p j))

private theorem normalize_test :
    (sides.all fun a => sides.all fun b =>
      a == b || perms.any (fun p => sends p a 7 && sends p b 25)) = true := by
  native_decide

theorem normalize {a b} (ha : a ∈ sides) (hb : b ∈ sides) (ne : a ≠ b) :
    ∃ p, inj p ∧ onto p ∧ sends p a 7 ∧ sends p b 25 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp normalize_test a ha) b hb
  simp only [Bool.or_eq_true,beq_iff_eq, ne, false_or,List.any_eq_true,Bool.and_eq_true] at h
  obtain ⟨p,hp,h1,h2⟩ := h
  have h := (List.mem_filter.mp hp).2
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  exact ⟨p,h.1,h.2,h1,h2⟩

theorem preimage {p} (h : onto p) (i : Colour) : ∃ j, p j = i := by
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp (h i)
  exact ⟨j,beq_iff_eq.mp hj⟩

theorem eq {p} (h : inj p) (a b : Colour) : p a = p b ↔ a = b :=
  ⟨h a b,fun e => congrArg p e⟩

variable {n t : Nat} (f : Fin n → Fin n → Colour) (p : Colour → Colour)
def recolour (x y : Fin n) := p (f x y)

theorem balanced (hf : Balanced n t f) (ii : inj p) (sur : onto p) :
    Balanced n t (recolour f p) := by
  refine ⟨fun x y => congrArg p (hf.1 x y),?_⟩
  intro x i
  obtain ⟨j,rfl⟩ := preimage sur i
  rw [← hf.2 x j]
  congr 2
  funext y
  apply Bool.eq_iff_iff.mpr
  simp [recolour,eq ii]

theorem avoids (avoid : ¬Rainbow f) (ii : inj p) : ¬Rainbow (recolour f p) := by
  rintro ⟨x,y,a,b,c,hd,hu⟩
  apply avoid
  refine ⟨x,y,a,b,c,hd,fun i => ?_⟩
  simpa [recolour,eq ii] using hu (p i)

theorem twins {a b : Mask} {x y} (h : Twins f a x y) (s : sends p a b) :
    Twins (recolour f p) b x y := by
  intro z xz yz
  exact of_decide_eq_true s _ _ (h z xz yz)

theorem comp (ii : inj p) (x y : Fin n) (i j : Colour) :
    comparison (recolour f p) x y (p i) (p j) = comparison f x y i j := by
  simp [comparison,rawCount,recolour,eq ii]

theorem counts (ii : inj p) (x y : Fin n) :
    agreement (recolour f p) x y = agreement f x y := by
  simp [agreement,comparison_trace,recolour,eq ii]
end K23.Wedge
