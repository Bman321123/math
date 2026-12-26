import K23ComparisonCost

namespace K23.Trace

theorem envelope_cost (M : Matrix) (T lam l r : Int) (c : Colour)
    (Tn : 0 ≤ T) (ln : 0 ≤ lam)
    (l0 : 0 ≤ l) (lc : 2*l ≤ 5000000) (r0 : 0 ≤ r)
    (k0 : 0 ≤ tr M) (k2 : tr M ≤ 2*T)
    (dT : M c c ≤ T) (dK : M c c ≤ tr M) :
    1000000*norm M + T*((3250000-l+r)*tr M) - 5500000*(T*T) +
      l*(T*T) - 2*(r*(T*T)) ≤ 10 * cost M T lam c := by
  let K := tr M
  let V := norm M
  let b := M c c
  change 1000000*V + T*((3250000-l+r)*K) - 5500000*(T*T) + l*(T*T) - 2*(r*(T*T)) ≤ _
  unfold cost variation
  change _ ≤ 10*(if K<T then 25000*(4*V-(8*(T*T)+(K-2*T)*(K-2*T)))+200000*(K-b)
    else 25000*(4*V-(8*(T*T)+(K-2*T)*(K-2*T)))+75000*((K-T)*(6*T-K))+
      lam*(T*(K-T))+200000*(T-b))
  have tt (j : Int) : T*(T*j)=j*(T*T) := by ac_rfl
  have tk (j : Int) : T*(j*K)=j*(T*K) := by ac_rfl
  have tx (j v : Int) : T*(j*(v*K))=(j*v)*(T*K) := by ac_rfl
  have tx3 (j v w : Int) : T*(j*(v*(w*K)))=(j*v*w)*(T*K) := by ac_rfl
  have lx (x : Int) : lam*10*x = 10*(lam*x) := by ac_rfl
  by_cases h : K < T
  · rw [if_pos h]
    have a := Int.mul_nonneg (show 0 ≤ 2500000-l by omega)
      (Int.mul_nonneg Tn (show 0 ≤ T-K by omega))
    have b' := Int.mul_nonneg r0 (Int.mul_nonneg Tn (show 0 ≤ 2*T-K by omega))
    have c' := Int.mul_nonneg (show 0 ≤ K from k0) (show 0 ≤ T-K by omega)
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] at a b' c' ⊢
    simp only [tx3,tx,tk,tt,lx] at a b' c' ⊢
    omega
  · rw [if_neg h]
    have a := Int.mul_nonneg l0 (Int.mul_nonneg Tn (show 0 ≤ K-T by omega))
    have b' := Int.mul_nonneg r0 (Int.mul_nonneg Tn (show 0 ≤ 2*T-K by omega))
    have c' := Int.mul_nonneg (show 0 ≤ K-T by omega) (show 0 ≤ 2*T-K by omega)
    have d := Int.mul_nonneg ln (Int.mul_nonneg Tn (show 0 ≤ K-T by omega))
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] at a b' c' d ⊢
    simp only [tx3,tx,tk,tt,lx] at a b' c' d ⊢
    omega

end K23.Trace
