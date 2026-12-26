import K23WedgeSupport
import K23Triangle
import K23Paths

namespace K23.BinarySplits
open Cut K23.Paths

variable {t : Nat}
abbrev V (t : Nat) := Fin (6*t+1)
abbrev Colouring (t : Nat) := V t → V t → Colour

def binary (f : Colouring t) (s : Triangle.Mask) (x y : V t) : Bool :=
  decide (x ≠ y) && side s (f x y)

private def incidence (f : Colouring t) (x : V t) (i : Colour) (z : V t) : Nat :=
  if z != x && f x z == i then 1 else 0

private theorem degreeOne {f : Colouring t} (hf : Balanced (6*t+1) t f) (x : V t) (i : Colour) :
    total (List.finRange (6*t+1)) (incidence f x i) = t := by
  have h := hf.2 x i
  rw [←List.countP_eq_length_filter] at h
  refine Eq.trans ?_ h
  induction List.finRange (6*t+1) with
  | nil => rfl
  | cons a as ih =>
    change incidence f x i a + total as _ = _
    rw [ih,List.countP_cons,Nat.add_comm]
    rfl

private theorem swap (xs : List (V t)) (g : V t → Colour → Nat) :
    total xs (fun z => sumSix (g z)) =
    sumSix (fun i => total xs (fun z => g z i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change sumSix (g x) + total xs _ =
      sumSix (fun i => g x i + total xs (fun z => g z i))
    rw [ih]
    exact (Paths.add (List.finRange 6) (g x) (fun i => total xs (fun z => g z i))).symm

theorem regular {f : Colouring t} (hf : Balanced (6*t+1) t f)
    {s : Triangle.Mask} (hs : s ∈ Triangle.sides) (x : V t) :
    degree (List.finRange (6*t+1)) (binary f s) x = 3*t := by
  let g := fun z i => if side s i then incidence f x i z else 0
  have single : ∀ (s : Triangle.Mask) (j : Colour),
      sumSix (fun i => if side s i then (if j == i then 1 else 0) else 0) =
        (if side s j then 1 else 0) := by native_decide
  have point (z : V t) : (if binary f s x z then 1 else 0) = sumSix (g z) := by
    by_cases h : x = z
    · subst z; simp [binary,g,incidence]; rfl
    · simpa [binary,h,g,incidence,Ne.symm h] using (single s (f x z)).symm
  have each (i : Colour) : total (List.finRange (6*t+1)) (fun z => g z i) =
      (if side s i then t else 0) := by
    unfold g
    by_cases h : side s i
    · simp only [h,if_true]; exact degreeOne hf x i
    · simp [h]
      induction List.finRange (6*t+1) <;> simp_all [total]
  unfold degree
  simp only [point,swap,each]
  have valid : Triangle.sides.all (fun s => sumSix (fun i => if side s i then 1 else 0) == 3) := by native_decide
  have e := beq_iff_eq.mp (List.all_eq_true.mp valid s hs)
  have id (i : Colour) : (if side s i then t else 0) = t*(if side s i then 1 else 0) := by split <;> simp
  simp only [id]
  change total (List.finRange 6) (fun i => t*(if side s i then 1 else 0)) = _
  rw [Paths.mul]
  change t * sumSix (fun i => if side s i then 1 else 0) = _
  rw [e,Nat.mul_comm]

private theorem witnessCover :
    (Wedge.containers.all fun R => Triangle.sides.all fun s =>
      Trace.palette.any fun a => Trace.palette.any fun b =>
        decide (∀ i j, R i j = true → side s i ≠ side s j →
          i=a ∨ i=b ∨ j=a ∨ j=b)) = true := by native_decide

theorem crossings {f : Colouring t} (hf : Balanced (6*t+1) t f) (avoid : ¬Rainbow f)
    {s : Triangle.Mask} (hs : s ∈ Triangle.sides) (x y : V t) (xy : x ≠ y) :
    total (List.finRange (6*t+1)) (fun z => if x ≠ z ∧ y ≠ z ∧
      binary f s x z ≠ binary f s y z then 1 else 0) ≤ 4*t := by
  obtain ⟨R,hR,allowed⟩ := Wedge.contained f hf avoid x y xy
  have pair := List.all_eq_true.mp (List.all_eq_true.mp witnessCover R hR) s hs
  simp only [List.any_eq_true,decide_eq_true_eq] at pair
  obtain ⟨a,_,b,_,h⟩ := pair
  let cost := fun z => incidence f x a z + incidence f x b z +
      (incidence f y a z + incidence f y b z)
  have bound : total (List.finRange (6*t+1)) cost = 4*t := by
    simp only [cost,Paths.add,degreeOne hf]
    omega
  rw [←bound]
  apply Paths.mono
  intro z _
  split
  next he =>
    obtain ⟨xz,yz,diff⟩ := he
    simp [binary,xz,yz] at diff
    rcases h _ _ (allowed z xz yz) diff with e|e|e|e <;>
      simp [cost,incidence,e,Ne.symm xz,Ne.symm yz] <;> omega
  next => exact Nat.zero_le _

end K23.BinarySplits
