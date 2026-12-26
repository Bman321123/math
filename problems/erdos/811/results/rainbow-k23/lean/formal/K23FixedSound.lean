import K23Charge
import K23Wedge

/-! Bounds for the two incident charges and the raw endpoint dot product. -/
namespace K23.Wedge
open Trace

variable {n : Nat} (f : Fin n → Fin n → Colour) (x y : Fin n)

private theorem total_le {α : Type} (s : List α) {p q : α → Int} (h : ∀ i, p i ≤ q i) :
    total s p ≤ total s q := by
  induction s with
  | nil => exact Int.le_refl _
  | cons i is ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    exact Int.add_le_add (h i) ih

private theorem pair_le {p q : Matrix} (h : ∀ i j, p i j ≤ q i j) :
    pairs palette p ≤ pairs palette q :=
  total_le palette fun i => total_le palette (h i)

def offWeights (U : Matrix) : Int :=
  pairs palette fun i j => if i=j then 0 else U i j

theorem charge_bound (U : Matrix) (u c : Int)
    (eq : ∀ i, U i i = u) (nn : ∀ i j, i ≠ j → 0 ≤ U i j)
    (cap : ∀ i j, i ≠ j → (K23.comparison f x y i j : Int) ≤ c) :
    charge f x y U ≤ u * (sumSix (fun i => K23.comparison f x y i i) : Int) +
      c * offWeights U := by
  rw [←charge_diag]
  unfold charge offWeights
  simp only [pairs,lmul,←Trace.add]
  apply total_le
  intro i
  apply total_le
  intro j
  by_cases e : i=j
  · subst j; simp [eq]
  · simp [e]
    exact Int.mul_le_mul_of_nonneg_right (cap i j e) (nn i j e)

def arcMatrix (w : Six.Row) (k : Nat) : Matrix := fun i j => Six.arc w k i.val j.val
def dotMatrix (w : Six.Row) : Matrix := fun i j => w[22+6*i.val+j.val]!
def penaltyAt (v : Int) : Int :=
  ([0,1,2,3,4,5,6] : List Int).foldl (fun m i => max m (i*v-i*i*Six.D)) 0
def penalty (w : Six.Row) := pairs palette fun i j => penaltyAt (dotMatrix w i j)
def rawDot (U : Matrix) := pairs palette fun i j => (rawCount f x y i j : Int) * U i j
def rawNorm := pairs palette fun i j => (rawCount f x y i j : Int) * rawCount f x y i j

private theorem checkFixed :
    (Six.fixed.all fun w => w.size == 118 &&
      ([0,1] : List Nat).all (fun k =>
        offWeights (arcMatrix w k) == Six.sum w (58+30*k) (88+30*k) &&
        palette.all fun i => palette.all fun j => arcMatrix w k i j ≥ 0)) = true := by
  native_decide

theorem arc_bound (w : Six.Row) (hw : w ∈ Six.fixed) (k : Nat) (hk : k ≤ 1)
    (c : Int) (cap : ∀ i j, i ≠ j → (K23.comparison f x y i j : Int) ≤ c) :
    charge f x y (arcMatrix w k) ≤
    w[19+k]! * (sumSix (fun i => K23.comparison f x y i i) : Int) +
    c * Six.sum w (58+30*k) (88+30*k) := by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkFixed w hw)
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.2 k (by simp; omega))
  rw [←eq_of_beq hh.1]
  apply charge_bound
  · intro i; simp [arcMatrix,Six.arc]
  · intro i j _
    have here (a : Colour) : a ∈ palette := by revert a; decide
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hh.2 i (here i)) j (here j))
  · exact cap

private theorem penalty_bound (v : Int) (a : Nat) (ha : a ≤ 6) :
    (a : Int) * v ≤ Six.D * ((a : Int)*a) + penaltyAt v := by
  let q := fun i : Int => i*v-i*i*Six.D
  have bound (l : List Int) (m : Int) :
      m ≤ l.foldl (fun b i => max b (q i)) m ∧
      ∀ j ∈ l, q j ≤ l.foldl (fun b i => max b (q i)) m := by
    induction l generalizing m with
    | nil => simp
    | cons i l ih =>
      obtain ⟨h,g⟩ := ih (max m (q i))
      refine ⟨Int.le_trans (Int.le_max_left _ _) h, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Int.le_trans (Int.le_max_right _ _) h
      · exact g j hj
  have h : q a ≤ penaltyAt v :=
    (bound [0,1,2,3,4,5,6] 0).2 a (by simp; omega)
  dsimp only [q] at h
  rw [Int.mul_comm Six.D]
  omega

theorem raw_bound (hf : Balanced n 6 f) (xy : x ≠ y) (i j : Colour) :
    rawCount f x y i j ≤ 6 := by
  have aux (p : Colour → Nat) (s : List Colour) (mem : j ∈ s) : p j ≤ (s.map p).sum := by
    induction s with
    | nil => simp at mem
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | h
      · omega
      · have := ih h; omega
  have u : j ∈ List.finRange 6 := by clear aux; revert j; decide
  have h : K23.comparison f x y i j ≤ sumSix (K23.comparison f x y i) :=
    aux _ _ u
  rw [comparison_row f x y xy hf i] at h
  unfold K23.comparison at h
  omega

theorem raw_dot_bound (hf : Balanced n 6 f) (xy : x ≠ y) (w : Six.Row) :
    rawDot f x y (dotMatrix w) ≤ Six.D * rawNorm f x y + penalty w := by
  unfold rawDot rawNorm penalty
  simp only [pairs,Trace.lmul,←Trace.add]
  exact total_le palette fun i => total_le palette fun j =>
    penalty_bound _ _ (raw_bound f x y hf xy i j)

private theorem base_check :
    ((Six.fixed ++ Six.normal).all fun w =>
      Six.base w == 6*Six.sum w 0 18 + w[18]! - penalty w) = true := by native_decide

theorem base_eq (w : Six.Row) (hw : w ∈ Six.fixed ++ Six.normal) :
    Six.base w = 6*Six.sum w 0 18 + w[18]! - penalty w :=
  eq_of_beq (List.all_eq_true.mp base_check w hw)

theorem charge_raw (U : Matrix) :
    charge f x y U = rawDot f x y U + U (f x y) (f x y) := by
  let a := f x y
  let P : Matrix := fun i j => if a=i ∧ a=j then U i j else 0
  have hp : pairs palette P = U a a := by
    unfold pairs
    rw [←Trace.delta a (fun i => U i a)]
    congr 1
    funext i
    by_cases e : a=i
    · simp only [P,e,true_and,if_true]
      exact Trace.delta i (U i)
    · simp only [P,e,false_and,if_false,Trace.zero]
  have split (i j : Colour) :
      (K23.comparison f x y i j : Int) * U i j =
      (rawCount f x y i j : Int) * U i j + P i j := by
    unfold K23.comparison P a
    by_cases e : f x y=i
    · subst i; by_cases h : f x y=j <;> simp [h,Int.add_mul]
    · simp [e]
  unfold charge rawDot
  simp only [pairs,split,Trace.add]
  rw [show U (f x y) (f x y) = pairs palette P from hp.symm]
  rfl

end K23.Wedge
