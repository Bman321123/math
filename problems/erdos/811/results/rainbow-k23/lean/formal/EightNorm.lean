import EightEnergy

namespace K23.DegreeEight
open Trace Wedge
open DegreeSix (sameEntries)

private theorem nat_total (g : Colour → Nat) :
    total palette (fun i => ↑(g i)) = ↑(sumSix g) := by
  unfold palette total sumSix
  induction List.finRange 6 with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]

theorem trace_count (f : Coloring) (x y : V) :
    tr (Trace.comparison f x y) = ↑(count f x y) := by
  simp only [tr,count,Triangle.agreement,sameEntries,nat_total]

theorem monotone (g h : Colour → Int) (p : ∀ i, g i ≤ h i) :
    total palette g ≤ total palette h := by
  unfold total palette
  induction List.finRange 6 with
  | nil => exact Int.le_refl _
  | cons i l ih => exact Int.add_le_add (p i) ih

private theorem entry_le (g : Colour → Int) (nn : ∀ i, 0 ≤ g i)
    (i : Colour) : g i ≤ total palette g := by
  have h := monotone (fun j => if i=j then g j else 0) g
    (by intro j; dsimp; split <;> first | exact Int.le_refl _ | exact nn _)
  rw [show total palette (fun j => if i=j then g j else 0) = g i from delta i g] at h
  exact h

-- Potentials for the lower bounds with slopes minus four and minus two.
private def Y (steep : Bool) (R : Container) (i : Colour) : Int :=
  let d := fun j => Cut.card (R j)
  if steep then
    if palette.any (fun j => d j == 2) then (if d i == 2 then 36 else 12)
    else if palette.any (fun j => d j == 6) then (if d i == 6 then 0 else 30)
    else if d i == 1 then 60 else if d i == 5 then 12 else 20
  else
    if palette.any (fun j => d j == 2) then
      (if d i == 2 then 36 else if d i == 6 then 0 else 16)
    else if palette.any (fun j => d j == 6) then (if d i == 6 then 0 else 27)
    else if d i == 1 then 54 else if d i == 5 then 11 else 18

private def planeSlope (steep : Bool) : Int := if steep then 4 else 2
private def planeIntercept (steep : Bool) : Int := if steep then 176 else 156

private def planeCost (steep : Bool) (R : Container) (i j : Colour) : Int :=
  let p := Y steep R i + Y steep R j - (if i=j then 6 * planeSlope steep else 0)
  if R i j then p*p else 0

private theorem planes (steep : Bool) : containers.all (fun R =>
    144 * planeIntercept steep - 143 ≤ 384 * total palette (Y steep R) -
      pairs palette (planeCost steep R)) := by cases steep <;> native_decide

private theorem scalar : ∀ y : Fin 121, ∀ m : Fin 9, ∀ d steep : Bool,
    let a : Int := y.val
    let b : Int := m.val
    let p := a - (if d then 6 * planeSlope steep else 0)
    24*(a*b) - p*p ≤ 144*(b*b) + (if d then 144 * planeSlope steep * b else 0) := by
  native_decide

private theorem yrange (steep : Bool) : containers.all
    (fun R => decide (∀ i : Colour, 0 ≤ Y steep R i ∧ Y steep R i ≤ 60)) := by
  cases steep <;> native_decide

private theorem tangent (steep : Bool) (M : Trace.Matrix) (R : Container) (hR : R ∈ containers)
    (row : ∀ i, total palette (M i) = 8)
    (col : ∀ j, total palette (fun i => M i j) = 8)
    (nn : ∀ i j, 0 ≤ M i j) (supp : ∀ i j, 0 < M i j → R i j) :
    planeIntercept steep ≤ norm M + planeSlope steep * tr M := by
  have point (i j : Colour) :
      (24*Y steep R i)*M i j + (24*Y steep R j)*M i j - planeCost steep R i j ≤
        144*(M i j*M i j) + (144 * planeSlope steep)*(if i=j then M i j else 0) := by
    have yr := of_decide_eq_true (List.all_eq_true.mp (yrange steep) R hR)
    have m0 := nn i j
    have m6 := entry_le (M i) (nn i) j
    rw [row] at m6
    have yi := yr i
    have yj := yr j
    have sc := scalar ⟨(Y steep R i+Y steep R j).toNat,by omega⟩ ⟨(M i j).toNat,by omega⟩ (decide (i=j)) steep
    simp only [Int.toNat_of_nonneg (show 0 ≤ Y steep R i + Y steep R j by omega),
      Int.toNat_of_nonneg m0,decide_eq_true_eq,Int.add_mul] at sc
    rw [Int.mul_assoc,Int.mul_assoc 24]
    unfold planeCost
    by_cases r : R i j
    · rw [if_pos r]; split <;> simp_all only [if_true, if_false, Int.mul_zero] <;> omega
    · have h : M i j = 0 := by exact Int.le_antisymm (Int.not_lt.mp (fun a => r (supp i j a))) m0
      simp [r,h]
  have bound := monotone _ _ (fun i => monotone _ _ (point i))
  have d (i : Colour) : total palette (fun j => if i=j then M i j else 0) = M i i :=
    delta i (M i)
  have left : total palette (fun i => total palette (fun j => 24*Y steep R i * M i j)) =
      192 * total palette (Y steep R) := by
    simp only [← lmul,row]
    rw [lmul]
    congr 1; funext i; omega
  have right : total palette (fun i => total palette (fun j => 24*Y steep R j * M i j)) =
      192 * total palette (Y steep R) := by
    rw [swap]
    simp only [← lmul,col]
    rw [lmul]
    congr 1; funext i; omega
  have plane := List.all_eq_true.mp (planes steep) R hR
  simp only [decide_eq_true_eq,pairs] at plane
  simp only [sub,add] at bound
  rw [left,right] at bound
  simp only [←lmul,d] at bound
  change planeIntercept steep ≤ (total palette fun x => total palette fun y => M x y * M x y) +
    planeSlope steep * total palette (fun x => M x x)
  cases steep <;> simp [planeSlope,planeIntercept] at plane bound ⊢ <;> omega
private theorem diagonalBound (M : Trace.Matrix) (nn : ∀ i j, 0 ≤ M i j) :
    16 * tr M - 384 ≤ norm M := by
  have d (i : Colour) : 16 * M i i - 64 ≤ total palette (fun j => M i j * M i j) := by
    have sq : 0 ≤ (8-M i i)*(8-M i i)  := by
      rcases Int.le_total 0 (8-M i i) with h|h
      · exact Int.mul_nonneg h h
      · have hh := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
        simpa only [Int.neg_mul_neg] using hh
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at sq
    have h := entry_le (fun j => M i j * M i j) (fun j => Int.mul_nonneg (nn i j) (nn i j)) i
    exact Int.le_trans (by omega) h
  have h := monotone _ _ d
  rw [sub,←lmul,constant,show palette.length = 6 by rfl] at h
  exact h

private theorem ends : ∀ k : Fin 49, ∀ c : Fin 9,
    let a : Int := k.val
    let b : Int := c.val
    let v := 8000000 + 100000*(a*a - max (176-4*a) (max (156-2*a) (16*a-384)) - 2*(a-b)) +
      5100000*(8-a)
    (a ≥ 8 → v ≤ 0) ∧ (a ≥ 12 → v ≤ -12000000) := by native_decide

variable {f : Coloring} {x y : V}

theorem energy_bounds (hf : Balanced 49 8 f) (avoid : ¬Rainbow f) (xy : x ≠ y) :
    (count f x y ≥ 8 → energy f x y ≤ 0) ∧
    (count f x y ≥ 12 → energy f x y ≤ -12000000) := by
  let M := Trace.comparison f x y
  obtain ⟨R,hR,allowed⟩ := contained f hf avoid x y xy
  have row (i : Colour) : total palette (M i) = 8 := by
    change total palette (fun j => M i j) = 8
    simp only [M,sameEntries,nat_total,comparison_row f x y xy hf]
    rfl
  have col (j : Colour) : total palette (fun i => M i j) = 8 := by
    simp only [M,sameEntries,nat_total,comparison_col f x y xy hf]
    rfl
  have nn (i j : Colour) : 0 ≤ M i j := by simp [M,sameEntries]
  have supp (i j : Colour) (pos : 0 < M i j) : R i j := by
    by_cases h : i = j
    · subst j; exact (properties hR i i).1
    simp [M,sameEntries,K23.comparison,h,rawCount_pos] at pos
    obtain ⟨z,xz,yz,rfl,rfl⟩ := pos
    exact allowed z xz yz
  have diag (i : Colour) : M i i ≤ 8 := by
    have h := entry_le (M i) (nn i) i
    rw [row] at h
    exact h
  have K := monotone _ _ diag
  rw [constant,show palette.length = 6 by rfl] at K
  have htr : total palette (fun i => M i i) = ↑(count f x y) := trace_count f x y
  rw [htr] at K
  have tan := tangent true M R hR row col nn supp
  have tan2 := tangent false M R hR row col nn supp
  simp only [planeIntercept, planeSlope, if_true, Bool.false_eq_true, if_false] at tan tan2
  have db := diagonalBound M nn
  let c := f x y
  have hi := diag c
  have lo := nn c c
  have h := ends ⟨count f x y,by omega⟩ ⟨(M c c).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg lo] at h
  have a : tr M = ↑(count f x y) := htr
  have e : energy f x y = 8000000 + 100000*(tr M*tr M - norm M -
    2*(tr M - M c c)) + 5100000*(8-tr M) := rfl
  rw [a] at tan tan2 db e
  omega

end K23.DegreeEight
