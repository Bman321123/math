import K23GridRate

namespace K23.Grid
open GeneralCycles TripleBlocks
variable {t k : Nat}

theorem sq_nn (n : Nat) : 0 ≤ sq n :=
  Int.mul_nonneg (Int.ofNat_nonneg n) (Int.ofNat_nonneg n)

theorem scale_sq (ht : 0 < t) (s : Nat) : sq (index t s)*sq t ≤ 1600*sq s := by
  have h := (bucket ht s).1
  have m : index t s*index t s*(t*t) ≤ 1600*(s*s) := by
    rw [show 1600=40*40 by decide,show 40*40*(s*s)=40*s*(40*s) by ac_rfl,
      show index t s*index t s*(t*t) = index t s*t*(index t s*t) by ac_rfl]
    exact Nat.mul_le_mul h h
  simpa only [sq,Int.natCast_mul] using Int.ofNat_le.mpr m

private theorem gain_aux (T K I : Int) (tn : 0 ≤ T) (kn : K ≤ T) (e : I*T ≤ 40*K) :
    1600*Trace.linearGain T 29000 K ≤
      (404000*40*(40-I)+75000*((40-I)*(40-I)))*(T*T) := by
  let D := T-K
  let d := 40-I
  have h : 40*D ≤ d*T := by unfold d D; rw [Int.sub_mul]; omega
  have n : 0 ≤ D := by unfold D; omega
  have a := Int.mul_le_mul_of_nonneg_right h tn
  have b := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ 40*D by omega)
  have c := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ d*T by omega)
  rw [show 40*D*T = 40*(T*D) by ac_rfl,show d*T*T = d*(T*T) by ac_rfl] at a
  rw [show 40*D*(40*D) = 1600*(D*D) by rw [show (1600:Int)=40*40 by decide]; ac_rfl,
    Int.mul_comm (d*T)] at b
  rw [show d*T*(d*T) = d*d*(T*T) by ac_rfl,Int.mul_comm (d*T) (40*D)] at c
  change 1600*((375000*T+29000*T-200000)*D+75000*(D*D)) ≤
    (404000*40*d+75000*(d*d))*(T*T)
  simp only [Int.add_mul,Int.sub_mul,Int.mul_assoc] at b c ⊢
  omega

theorem gain_est (h : k < t) : 1600*reward t 29000 k ≤ gain (index t k)*sq t := by
  rw [reward,if_pos h]
  apply gain_aux _ _ _ (by omega) (by omega)
  simpa only [Int.natCast_mul] using Int.ofNat_le.mpr (bucket (show 0 < t by omega) k).1

theorem scalar (ht : 0 < t) : Scalar t 29000 (price t) (res t) (levels t) := by
  intro k s r hk low hs hr
  have i : index t k < 20 := (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
  have a := table ⟨_,i⟩ ⟨index t s,by have := idx_le ht hs; omega⟩
    ⟨index t r,by have := idx_le ht hr; omega⟩
  have b := Int.mul_le_mul_of_nonneg_right a (sq_nn t)
  simp only [Int.add_mul,Int.mul_assoc] at b
  have := scale_sq ht s
  have := scale_sq ht r
  have := credit_est ht k s r
  have := gain_est (show k < t by omega)
  unfold price res
  omega

theorem above (ht : 0 < t) (k : Nat) (_ : 0 < k) (hi : t ≤ 2*k) :
    reward t 29000 k ≤ price t k + res t k := by
  by_cases h : k < t
  · have i : 20 ≤ index t k := (Nat.le_div_iff_mul_le ht).mpr (by omega)
    have a := (bounds ⟨_,idx h⟩).2.2.2 i
    have b := Int.mul_le_mul_of_nonneg_right a (sq_nn t)
    simp only [Int.mul_assoc,Int.add_mul] at b
    have := gain_est h
    unfold price res
    omega
  have i : 40 ≤ index t k := (Nat.le_div_iff_mul_le ht).mpr (by omega)
  have e : score (index t k) = 0 := by
    unfold score
    rw [getElem?_neg] <;> first | rfl | (change ¬index t k < 40; omega)
  simp [reward,h,price,res,e,fee,show ¬index t k < 30 by omega]

end K23.Grid
