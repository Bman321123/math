import K23EndpointCost
import K23EndpointLinear

namespace K23.DegreeSix
open Wedge

def normalTargets : List (Int × Int) := [(3,2025000),(4,916660),(5,450000)]

def normalCases (d : Six.Case) : Bool :=
  normalTargets.all fun (j,target) =>
    let eligible := (Six.normal.filter fun w => d.1.all (Six.ordinary w)).filter fun w =>
      (j < 5 || 2*w[21]! ≤ 35*Six.D) &&
        Six.base w + 6*w[21]! - j*(w[19]!+w[20]!) ≥ 214*Six.D + 36*target
    d.2.all fun h => eligible.any fun w => Six.internal w h

theorem check_cases (d : Six.Case) : Six.check d = (normalCases d || Six.exceptional d) := rfl

private theorem normalData :
    (Six.normal.all fun w =>
      decide (w.size = 58 ∧ 0 ≤ w[19]! ∧ 0 ≤ w[20]! ∧ 0 ≤ w[21]!)) = true := by
  native_decide

private theorem normalCharge {w : Six.Row} (hs : w.size = 58)
    (f : Coloring) (x y : V) (k : Nat) :
    charge f x y (arcMatrix w k) = w[19+k]! * (count f x y : Int) := by
  have h : arcMatrix w k = fun i j => w[19+k]! * (if i=j then 1 else 0) := by
    funext i j
    by_cases e : i = j
    · subst j; simp [arcMatrix,Six.arc]
    · have hv : i.val ≠ j.val := fun h => e (Fin.ext h)
      simp [arcMatrix,Six.arc,hs,e,hv]
  rw [h,charge_diag]
  rfl

private theorem normalLevel (f : Coloring) (x y z : V)
    (a : count f x y ≤ 5) (b : count f x z ≤ 5) :
    ∃ j target : Int, (j,target) ∈ normalTargets ∧
      (count f x y : Int) ≤ j ∧ (count f x z : Int) ≤ j ∧
      10 * min (prices f x y) (prices f x z) ≤ 36*target := by
  have left := Int.min_le_left (prices f x y) (prices f x z)
  have right := Int.min_le_right (prices f x y) (prices f x z)
  by_cases l : count f x y ≤ 3 ∧ count f x z ≤ 3
  · refine ⟨3,2025000,by simp [normalTargets],by omega,by omega,?_⟩
    have h := (fee_bounds (comparison f x y) (count f x y)).2
    change prices f x y ≤ 7290000 at h
    omega
  by_cases m : count f x y ≤ 4 ∧ count f x z ≤ 4
  · refine ⟨4,916660,by simp [normalTargets],by omega,by omega,?_⟩
    have hh : count f x y = 4 ∨ count f x z = 4 := by omega
    rcases hh with h|h
    · have ee : prices f x y = 3299976 := by unfold prices; rw [h]; rfl
      omega
    · have ee : prices f x z = 3299976 := by unfold prices; rw [h]; rfl
      omega
  · refine ⟨5,450000,by simp [normalTargets],by omega,by omega,?_⟩
    have hh : count f x y = 5 ∨ count f x z = 5 := by omega
    rcases hh with h|h
    · have ee : prices f x y = 1620000 := by unfold prices; rw [h]; rfl
      omega
    · have ee : prices f x z = 1620000 := by unfold prices; rw [h]; rfl
      omega

theorem normal_sound {f : Coloring} (hf : Balanced 37 6 f) {x y z : V}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) {d : Six.Case}
    (rd : Realizes f x y z d) (ok : normalCases d)
    (a : count f x y ≤ 5) (b : count f x z ≤ 5)
    (lo : 4 ≤ count f y z) (hi : count f y z ≤ 9)
    (tri : count f y z < 6 → 14 ≤ count f x y + count f x z + count f y z) :
    min (prices f x y) (prices f x z) ≤ costs f y z := by
  obtain ⟨j,target,hm,ja,jb,mt⟩ := normalLevel f x y z a b
  have oj := List.all_eq_true.mp ok (j,target) hm
  dsimp only at oj
  obtain ⟨w,ww,inside⟩ := List.any_eq_true.mp (List.all_eq_true.mp oj _ rd.2)
  obtain ⟨ww,hh⟩ := List.mem_filter.mp ww
  obtain ⟨hn,ord⟩ := List.mem_filter.mp ww
  obtain ⟨hs,na,nb,nl⟩ := of_decide_eq_true (List.all_eq_true.mp normalData w hn)
  obtain ⟨cap,bd⟩ := Bool.and_eq_true_iff.mp hh
  simp only [Bool.or_eq_true,decide_eq_true_eq] at cap
  have lb := of_decide_eq_true bd
  have d0 := linear_sound hf xy xz yz rd (List.mem_append_right _ hn) ord inside
  rw [normalCharge hs,normalCharge hs] at d0
  simp only [ell,hs,beq_self_eq_true,if_true] at d0
  change _ ≤ Six.D * rawNorm f y z + w[19]! * (count f x y : Int) +
    w[20]! * (count f x z : Int) at d0
  have ga := Int.mul_le_mul_of_nonneg_left ja na
  have gb := Int.mul_le_mul_of_nonneg_left jb nb
  have cp : (count f y z : Int) < 6 → 2*w[21]! ≤ 35*Six.D := by
    intro k
    have h := tri (by omega)
    rcases cap with cap|cap
    · omega
    · exact cap
  have off := normal_offset (k := (count f y z : Int)) (by omega) (by omega) nl cp
  simp only [Six.D,Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_comm] at ga gb lb d0 off
  have e := costs_eq_scaled yz lo hi
  unfold Six.D at e
  omega

end K23.DegreeSix
