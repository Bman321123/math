import EightNorm
import EightEndpointData

namespace K23.DegreeEight
open Trace Wedge EightEndpoint

def endpointOffset (k : Int) : Int :=
  if k < 8 then (8*k-193)*Six.D + 250000*k*(8-k)
  else (30*k-369)*Six.D + (k-8)*(15-k)*Six.D

theorem costs_eq_scaled {f : Coloring} {x y : V} (xy : x ≠ y)
    (lo : 6 ≤ count f x y) (hi : count f x y ≤ 11) :
    10 * costs f x y = Six.D * rawNorm f x y + endpointOffset (count f x y) := by
  have d : Trace.comparison f x y (f x y) (f x y) = DegreeSix.rawTable f x y (f x y) (f x y) + 1 := by
    rw [DegreeSix.aug]; simp
  unfold costs energy Trace.gain
  rw [if_pos ⟨xy,lo⟩]
  dsimp only
  rw [trace_count,DegreeSix.norm_aug,d]
  have h : count f x y = 6 ∨ count f x y = 7 ∨ count f x y = 8 ∨
      count f x y = 9 ∨ count f x y = 10 ∨ count f x y = 11 := by omega
  rcases h with h|h|h|h|h|h <;> rw [h] <;> simp [gain,endpointOffset,Six.D] <;> omega

private theorem penalty_bound (v : Int) (a : Nat) (ha : a ≤ 8) :
    (a : Int) * v ≤ Six.D * ((a : Int)*a) + rawPenaltyAt v := by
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
  have h : q a ≤ rawPenaltyAt v :=
    (bound [0,1,2,3,4,5,6,7,8] 0).2 a (by simp; omega)
  dsimp only [q] at h
  rw [Int.mul_comm Six.D]
  omega

theorem raw_bound {f : Coloring} (hf : Balanced 49 8 f) {x y : V} (xy : x ≠ y) (i j : Colour) :
    rawCount f x y i j ≤ 8 := by
  have aux (p : Colour → Nat) (s : List Colour) (mem : j ∈ s) : p j ≤ (s.map p).sum := by
    induction s with
    | nil => simp at mem
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | h
      · omega
      · have := ih h; omega
  have u : j ∈ List.finRange 6 := by clear aux; revert j; decide
  have h : K23.comparison f x y i j ≤ sumSix (K23.comparison f x y i) := aux _ _ u
  rw [comparison_row f x y xy hf i] at h
  unfold K23.comparison at h
  omega

private theorem raw_dot_bound {f : Coloring} (hf : Balanced 49 8 f) {x y : V} (xy : x ≠ y) (w : Six.Row) :
    rawDot f x y (dotMatrix w) ≤ Six.D * rawNorm f x y + rawPenalty w := by
  unfold rawDot rawNorm rawPenalty
  simp only [pairs,Trace.lmul,←Trace.add]
  exact monotone _ _ fun i => monotone _ _ fun j => penalty_bound _ _ (raw_bound hf xy i j)


theorem raw_endpoint {f : Coloring} (hf : Balanced 49 8 f) {x y z : V}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {d : Triangle.Branch} (rd : realized f x y z d)
    {j target : Int} (ok : raw d j target) (jl : j ≤ 6)
    (a : (count f x y : Int) ≤ j) (b : (count f x z : Int) ≤ j)
    (lo : 6 ≤ count f y z) (hi : count f y z ≤ 11)
    (tri : count f y z < 8 → 18 ≤ count f x y + count f x z + count f y z) :
    64*target ≤ 10 * costs f y z := by
  let c := f y z
  obtain ⟨w,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ rd.2)
  simp only [rawGood,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,hu,hv,hl,cap⟩,cert⟩,bd⟩ := h
  have H := applyDual f hf xy xz yz (realized_single rd) cert
  simp only [rawU,rawV,rawW,rawH] at H
  unfold rawW Wedge.diag at H
  rw [charge_diag,charge_diag,charge_add,charge_diag,charge_raw] at H
  change _ ≤ w[19]!*(count f x y : Int) + w[20]!*(count f x z : Int) +
    (rawDot f y z (dotMatrix w) + dotMatrix w c c +
    (30*Six.D-w[21]!)*(count f y z : Int)) at H
  have au := Int.mul_le_mul_of_nonneg_left a hu
  have bv := Int.mul_le_mul_of_nonneg_left b hv
  have dot := raw_dot_bound hf yz w
  have ec := costs_eq_scaled yz lo hi
  have K : count f y z = 6 ∨ count f y z = 7 ∨ count f y z = 8 ∨
      count f y z = 9 ∨ count f y z = 10 ∨ count f y z = 11 := by omega
  have small (h : count f y z < 8) : w[21]! ≤ 22*Six.D := by
    have t := tri h
    exact cap (by omega)
  dsimp [c] at H
  rcases K with k|k|k|k|k|k
  all_goals
    try have sl := small (by omega)
    rw [k] at H ec
    simp [endpointOffset,Six.D,Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_comm] at H ec bd au bv dot
    unfold Six.D at small
    omega

end K23.DegreeEight
