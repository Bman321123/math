import K23WedgeSupport
import K23Bound
import K23Energy

/-! High comparisons in section 9. A tangent plane on each support
gives norm + 3K ≥ 99. The diagonal tangent at 6 handles very large K. -/
namespace K23.DegreeSix
open Trace Wedge

private theorem nat_total (g : Colour → Nat) :
    total palette (fun i => ↑(g i)) = ↑(sumSix g) := by
  unfold palette total sumSix
  induction List.finRange 6 with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]

theorem trace_count (f : Coloring) (x y : V) :
    tr (Trace.comparison f x y) = ↑(count f x y) := by
  simp only [tr,count,sameEntries,nat_total]

private theorem monotone (g h : Colour → Int) (p : ∀ i, g i ≤ h i) :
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

-- Potentials in quarter units. The two barrier sizes are distinguished
-- by the presence of full rows and of rows of size two.
private def Y (R : Container) (i : Colour) : Int :=
  let d := fun j => Cut.card (R j)
  if palette.any (fun j => d j == 2) then (if d i == 2 then 18 else 6)
  else if palette.any (fun j => d j == 6) then (if d i == 6 then 0 else 15)
  else if d i == 1 then 30 else if d i == 5 then 6 else 10

private def cost (R : Container) (i j : Colour) : Int :=
  let p := Y R i + Y R j - (if i=j then 12 else 0)
  if R i j then p*p else 0

private theorem planes : containers.all (fun R =>
    6336 ≤ 192 * total palette (Y R) - pairs palette (cost R)) := by native_decide

private theorem scalar : ∀ y : Fin 61, ∀ m : Fin 7, ∀ d : Bool,
    let a : Int := y.val
    let b : Int := m.val
    let p := a - (if d then 12 else 0)
    16*(a*b) - p*p ≤ 64*(b*b) + (if d then 192*b else 0) := by native_decide

private theorem yrange : containers.all (fun R => decide (∀ i : Colour, 0 ≤ Y R i ∧ Y R i ≤ 30)) :=
  by native_decide

private theorem tangent (M : Matrix) (R : Container) (hR : R ∈ containers)
    (row : ∀ i, total palette (M i) = 6)
    (col : ∀ j, total palette (fun i => M i j) = 6)
    (nn : ∀ i j, 0 ≤ M i j) (supp : ∀ i j, 0 < M i j → R i j) :
    99 ≤ norm M + 3 * tr M := by
  have point (i j : Colour) :
      (16*Y R i)*M i j + (16*Y R j)*M i j - cost R i j ≤
        64*(M i j*M i j) + 192*(if i=j then M i j else 0) := by
    have yr := of_decide_eq_true (List.all_eq_true.mp yrange R hR)
    have m0 := nn i j
    have m6 := entry_le (M i) (nn i) j
    rw [row] at m6
    have yi := yr i
    have yj := yr j
    have sc := scalar ⟨(Y R i+Y R j).toNat,by omega⟩ ⟨(M i j).toNat,by omega⟩ (decide (i=j))
    simp only [Int.toNat_of_nonneg (show 0 ≤ Y R i + Y R j by omega),
      Int.toNat_of_nonneg m0,decide_eq_true_eq,Int.add_mul] at sc
    rw [Int.mul_assoc,Int.mul_assoc 16]
    unfold cost
    by_cases r : R i j
    · rw [if_pos r]; split <;> simp_all only [if_true, if_false, Int.mul_zero] <;> omega
    · have h : M i j = 0 := by exact Int.le_antisymm (Int.not_lt.mp (fun a => r (supp i j a))) m0
      simp [r,h]
  have bound := monotone _ _ (fun i => monotone _ _ (point i))
  have d (i : Colour) : total palette (fun j => if i=j then M i j else 0) = M i i :=
    delta i (M i)
  have left : total palette (fun i => total palette (fun j => 16*Y R i * M i j)) =
      96 * total palette (Y R) := by
    simp only [← lmul,row]
    rw [lmul]
    congr 1; funext i; omega
  have right : total palette (fun i => total palette (fun j => 16*Y R j * M i j)) =
      96 * total palette (Y R) := by
    rw [swap]
    simp only [← lmul,col]
    rw [lmul]
    congr 1; funext i; omega
  have plane := List.all_eq_true.mp planes R hR
  simp only [decide_eq_true_eq,pairs] at plane
  simp only [sub,add] at bound
  rw [left,right] at bound
  simp only [←lmul,d] at bound
  change 99 ≤ (total palette fun x => total palette fun y => M x y * M x y) +
    3 * total palette (fun x => M x x)
  omega
private theorem diagonalBound (M : Matrix) (nn : ∀ i j, 0 ≤ M i j) :
    12 * tr M - 216 ≤ norm M := by
  have d (i : Colour) : 12 * M i i - 36 ≤ total palette (fun j => M i j * M i j) := by
    have sq : 0 ≤ (6-M i i)*(6-M i i)  := by
      rcases Int.le_total 0 (6-M i i) with h|h
      · exact Int.mul_nonneg h h
      · have hh := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
        simpa only [Int.neg_mul_neg] using hh
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at sq
    have h := entry_le (fun j => M i j * M i j) (fun j => Int.mul_nonneg (nn i j) (nn i j)) i
    exact Int.le_trans (by omega) h
  have h := monotone _ _ d
  rw [sub,←lmul,constant,show palette.length = 6 by rfl] at h
  exact h

private theorem ends : ∀ k : Fin 37, ∀ c : Fin 7,
    let a : Int := k.val
    let b : Int := c.val
    let v := 4500000 + 100000*(a*a - max (99-3*a) (12*a-216) - 2*(a-b)) +
      3793000*(6-a)
    (a ≥ 6 → v ≤ 0) ∧ (a ≥ 9 → v ≤ -1620000) ∧ (a ≥ 10 → v ≤ -7290000) := by native_decide

variable {f : Coloring} {x y : V}

theorem energy_bounds (hf : Balanced 37 6 f) (avoid : ¬Rainbow f) (xy : x ≠ y) :
    (count f x y ≥ 6 → energy f x y ≤ 0) ∧
    (count f x y ≥ 9 → energy f x y ≤ -1620000) ∧
    (count f x y ≥ 10 → energy f x y ≤ -7290000) := by
  let M := Trace.comparison f x y
  obtain ⟨R,hR,allowed⟩ := contained f hf avoid x y xy
  have row (i : Colour) : total palette (M i) = 6 := by
    change total palette (fun j => M i j) = 6
    simp only [M,sameEntries,nat_total,comparison_row f x y xy hf]
    rfl
  have col (j : Colour) : total palette (fun i => M i j) = 6 := by
    simp only [M,sameEntries,nat_total,comparison_col f x y xy hf]
    rfl
  have nn (i j : Colour) : 0 ≤ M i j := by simp [M,sameEntries]
  have supp (i j : Colour) (pos : 0 < M i j) : R i j := by
    by_cases h : i = j
    · subst j; exact (properties hR i i).1
    simp [M,sameEntries,K23.comparison,h,rawCount_pos] at pos
    obtain ⟨z,xz,yz,rfl,rfl⟩ := pos
    exact allowed z xz yz
  have diag (i : Colour) : M i i ≤ 6 := by
    have h := entry_le (M i) (nn i) i
    rw [row] at h
    exact h
  have K := monotone _ _ diag
  rw [constant,show palette.length = 6 by rfl] at K
  have htr : total palette (fun i => M i i) = ↑(count f x y) := trace_count f x y
  rw [htr] at K
  have tan := tangent M R hR row col nn supp
  have db := diagonalBound M nn
  let c := f x y
  have hi := diag c
  have lo := nn c c
  have h := ends ⟨count f x y,by omega⟩ ⟨(M c c).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg lo] at h
  have a : tr M = ↑(count f x y) := htr
  have e : energy f x y = 4500000 + 100000*(tr M*tr M - norm M -
    2*(tr M - M c c)) + 3793000*(6-tr M) := rfl
  rw [a] at tan db e
  omega

theorem energy_ge10 (hf : Balanced 37 6 f) (avoid : ¬Rainbow f) (xy : x ≠ y)
    (h : count f x y ≥ 10) : energy f x y ≤ -7290000 :=
  (energy_bounds hf avoid xy).2.2 h

theorem energy_ge6 (hf : Balanced 37 6 f) (avoid : ¬Rainbow f) (xy : x ≠ y)
    (h : count f x y ≥ 6) : energy f x y ≤ 0 :=
  (energy_bounds hf avoid xy).1 h

end K23.DegreeSix
