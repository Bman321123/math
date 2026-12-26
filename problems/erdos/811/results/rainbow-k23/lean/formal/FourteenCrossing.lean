import K23WedgeSupport
import K23Triangle
import K23Paths

/-! Section 5 at degree fourteen. The binary projection has degree 42, and
each comparison has at most 56 crossings across any three-three split. -/
namespace K23.WedgeFourteen
open Cut

abbrev V := Fin 85
abbrev Coloring := V → V → Colour

def binary (f : Coloring) (s : Triangle.Mask) (x y : V) : Bool :=
  decide (x ≠ y) && side s (f x y)

private def incidence (f : Coloring) (x : V) (i : Colour) (z : V) : Nat :=
  if z != x && f x z == i then 1 else 0

variable {f : Coloring} {s : Triangle.Mask}

private theorem degreeOne (hf : Balanced 85 14 f) (x : V) (i : Colour) :
    Paths.total (List.finRange 85) (incidence f x i) = 14 := by
  rw [← hf.2 x i, ← List.countP_eq_length_filter]
  induction List.finRange 85 with
  | nil => rfl
  | cons a as ih =>
    change incidence f x i a + Paths.total as _ = _
    rw [ih,List.countP_cons,Nat.add_comm]
    rfl

private theorem swap (xs : List V) (g : V → Colour → Nat) :
    Paths.total xs (fun z => sumSix (g z)) =
    sumSix (fun i => Paths.total xs (fun z => g z i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change sumSix (g x) + Paths.total xs _ =
      sumSix (fun i => g x i + Paths.total xs (fun z => g z i))
    rw [ih]
    exact (Paths.add (List.finRange 6) (g x) (fun i => Paths.total xs (fun z => g z i))).symm

theorem binary_regular (hf : Balanced 85 14 f) (hs : s ∈ Triangle.sides) (x : V) :
    Paths.degree (List.finRange 85) (binary f s) x = 42 := by
  let g := fun z i => if side s i then incidence f x i z else 0
  have single : ∀ (s : Triangle.Mask) (j : Colour),
      sumSix (fun i => if side s i then (if j == i then 1 else 0) else 0) =
        (if side s j then 1 else 0) := by native_decide
  have eq (z : V) : (if binary f s x z then 1 else 0) = sumSix (g z) := by
    by_cases h : x = z
    · subst z; simp [binary,g,incidence]; rfl
    · simpa [binary,h,g,incidence,Ne.symm h] using (single s (f x z)).symm
  have each (i : Colour) : Paths.total (List.finRange 85) (fun z => g z i) =
      (if side s i then 14 else 0) := by
    unfold g
    cases side s i
    · change Paths.total (List.finRange 85) (fun _ => 0) = 0
      induction List.finRange 85 with
      | nil => rfl
      | cons a l ih =>
        change 0 + Paths.total l (fun _ => 0) = 0
        rw [ih]
    · exact degreeOne hf x i
  have valid : Triangle.sides.all (fun s => sumSix (fun i => if side s i then 14 else 0) == 42) :=
    by native_decide
  unfold Paths.degree
  simp only [eq,swap,each]
  exact eq_of_beq (List.all_eq_true.mp valid s hs)

private theorem cover : Wedge.containers.all (fun R => Triangle.sides.all fun s =>
    (List.finRange 6).any fun a => (List.finRange 6).any fun b =>
    decide (∀ i j : Colour, R i j → side s i ≠ side s j →
      i = a ∨ i = b ∨ j = a ∨ j = b)) := by native_decide

theorem binary_crossing (hf : Balanced 85 14 f) (avoid : ¬ Rainbow f)
    (hs : s ∈ Triangle.sides) (x y : V) (xy : x ≠ y) :
    Paths.total (List.finRange 85) (fun z => if x ≠ z ∧ y ≠ z ∧
      binary f s x z ≠ binary f s y z then 1 else 0) ≤ 56 := by
  obtain ⟨R,hR,allowed⟩ := Wedge.contained f hf avoid x y xy
  have pair := List.all_eq_true.mp (List.all_eq_true.mp cover R hR) s hs
  simp only [List.any_eq_true,decide_eq_true_eq] at pair
  obtain ⟨a,_,b,_,h⟩ := pair
  let cost := fun z => incidence f x a z + incidence f x b z +
      (incidence f y a z + incidence f y b z)
  have bound : Paths.total (List.finRange 85) cost = 56 := by
    simp only [cost,Paths.add,degreeOne hf]
  rw [← bound]
  apply Paths.mono
  intro z _
  split
  next he =>
    obtain ⟨xz,yz,diff⟩ := he
    simp [binary,xz,yz] at diff
    rcases h _ _ (allowed z xz yz) diff with e|e|e|e <;>
      simp [cost,incidence,e,Ne.symm xz,Ne.symm yz] <;> omega
  next => exact Nat.zero_le _

end K23.WedgeFourteen
