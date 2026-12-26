import K23EndpointCost
import TenNorm
import TenEndpointData

namespace K23.DegreeTen
open Trace Wedge
open EightEndpoint (rawU rawV rawH pack realized_single)
open TenEndpoint

def endpointOffset (k : Int) : Int :=
  37500000*k - 581*Six.D + (k-10)*(18500000-k*Six.D)

theorem costs_eq_scaled {f : Coloring} {x y : V} (xy : x ≠ y)
    (lo : 10 ≤ count f x y) (hi : count f x y ≤ 14) :
    10 * costs f x y = Six.D * rawNorm f x y + endpointOffset (count f x y) := by
  have d : Trace.comparison f x y (f x y) (f x y) = DegreeSix.rawTable f x y (f x y) (f x y) + 1 := by
    rw [DegreeSix.aug]; simp
  unfold costs energy Trace.comparisonEnergy Trace.gain
  rw [if_pos ⟨xy,show 6 ≤ count f x y by omega⟩]
  dsimp only
  rw [trace_count,DegreeSix.norm_aug,d]
  have h : count f x y = 10 ∨ count f x y = 11 ∨ count f x y = 12 ∨
      count f x y = 13 ∨ count f x y = 14 := by omega
  rcases h with h|h|h|h|h <;> rw [h] <;> simp [gain,endpointOffset,Six.D] <;> omega

private theorem penalty_bound (v : Int) (a : Nat) (ha : a ≤ 10) :
    (a : Int) * v ≤ Six.D * ((a : Int)*a) + TenEndpoint.penaltyAt v := by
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
  have h : q a ≤ TenEndpoint.penaltyAt v :=
    (bound [0,1,2,3,4,5,6,7,8,9,10] 0).2 a (by simp; omega)
  dsimp only [q] at h
  rw [Int.mul_comm Six.D]
  omega

theorem raw_bound {f : Coloring} (hf : Balanced 61 10 f) {x y : V} (xy : x ≠ y) (i j : Colour) :
    rawCount f x y i j ≤ 10 := by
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

private theorem raw_dot_bound {f : Coloring} (hf : Balanced 61 10 f) {x y : V} (xy : x ≠ y) (w : Six.Row) :
    rawDot f x y (dotMatrix w) ≤ Six.D * rawNorm f x y + TenEndpoint.penalty w := by
  unfold rawDot rawNorm TenEndpoint.penalty
  simp only [pairs,Trace.lmul,←Trace.add]
  exact monotone _ _ fun i => monotone _ _ fun j => penalty_bound _ _ (raw_bound hf xy i j)


theorem raw_endpoint {f : Coloring} (hf : Balanced 61 10 f) {x y z : V}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {d : Triangle.Branch} (rd : realized f x y z d)
    {j target : Int} (ok : raw d j target) (_jl : j ≤ 6)
    (a : (count f x y : Int) ≤ j) (b : (count f x z : Int) ≤ j)
    (lo : 10 ≤ count f y z) (hi : count f y z ≤ 14) :
    100*target ≤ 10 * costs f y z := by
  let c := f y z
  have rc := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨w,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp rc _ rd.2)
  simp only [rawGood,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,hu,hv,hl⟩,cert⟩,bd⟩ := h
  have H := applyDual f hf xy xz yz (realized_single rd) cert
  simp only [rawU,rawV,rawMatrix,rawH] at H
  unfold rawMatrix Wedge.diag at H
  rw [charge_diag,charge_diag,charge_add,charge_diag,charge_raw] at H
  change _ ≤ w[19]!*(count f x y : Int) + w[20]!*(count f x z : Int) +
    (rawDot f y z (dotMatrix w) + dotMatrix w c c +
    (37500000-w[21]!)*(count f y z : Int)) at H
  have au := Int.mul_le_mul_of_nonneg_left a hu
  have bv := Int.mul_le_mul_of_nonneg_left b hv
  have dot := raw_dot_bound hf yz w
  have ec := costs_eq_scaled yz lo hi
  have K : count f y z = 10 ∨ count f y z = 11 ∨ count f y z = 12 ∨
      count f y z = 13 ∨ count f y z = 14 := by omega
  dsimp [c] at H
  rcases K with k|k|k|k|k
  all_goals
    rw [k] at H ec
    simp [endpointOffset,Six.D,Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_comm] at H ec bd au bv dot
    omega

end K23.DegreeTen
