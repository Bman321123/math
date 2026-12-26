import K23NormBarrier
import TenEnergy

namespace K23.Trace

def variation (M : Matrix) (T : Int) :=
  25000 * (4*norm M - (8*(T*T)+(tr M-2*T)*(tr M-2*T)))

def cost (M : Matrix) (T lam : Int) (c : Colour) : Int :=
  if tr M < T then variation M T + 200000*(tr M-M c c)
  else variation M T + 75000*((tr M-T)*(6*T-tr M)) +
    lam*(T*(tr M-T)) + 200000*(T-M c c)

def linearGain (T lam K : Int) : Int :=
  (375000*T+lam*T-200000)*(T-K)+75000*((T-K)*(T-K))

theorem energy_cost {n t : Nat} (f : Fin n → Fin n → Colour) (x y : Fin n) (lam : Int) :
    let M := comparison f x y
    let T : Int := t
    comparisonEnergy t (125000*(T*T)) (625000*T+lam*T-200000) f x y +
      cost M T lam (f x y) =
      if tr M < T then linearGain T lam (tr M) else 0 := by
  let K := tr (comparison f x y)
  let T : Int := t
  let U := norm (comparison f x y)
  let c := comparison f x y (f x y) (f x y)
  unfold comparisonEnergy cost variation gain linearGain
  change 125000*(T*T)+100000*(K*K-U-2*(K-c))+(625000*T+lam*T-200000)*(T-K) +
    (if K<T then 25000*(4*U-(8*(T*T)+(K-2*T)*(K-2*T)))+200000*(K-c)
     else 25000*(4*U-(8*(T*T)+(K-2*T)*(K-2*T)))+75000*((K-T)*(6*T-K))+
       lam*(T*(K-T))+200000*(T-c)) =
    if K<T then (375000*T+lam*T-200000)*(T-K)+75000*((T-K)*(T-K)) else 0
  have tt (j : Int) : T*(T*j)=j*(T*T) := by ac_rfl
  have tk (j : Int) : T*(j*K)=j*(T*K) := by ac_rfl
  have tx (j v : Int) : T*(j*(v*K))=(j*v)*(T*K) := by ac_rfl
  by_cases h : K < T <;> simp only [h,if_true,if_false,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] <;>
    simp only [tx,tk,tt] <;> omega

theorem cost_nonnegative (M : Matrix) (T lam : Int) (c : Colour)
    (Tn : 0 ≤ T) (ln : 0 ≤ lam)
    (v : 0 ≤ variation M T) (kmax : tr M ≤ 6*T) (dT : M c c ≤ T) (dK : M c c ≤ tr M) :
    0 ≤ cost M T lam c := by
  unfold cost
  split
  · omega
  · rename_i h
    have h₁ := Int.mul_nonneg (show 0 ≤ tr M-T by omega) (show 0 ≤ 6*T-tr M by omega)
    have h₂ := Int.mul_nonneg ln (Int.mul_nonneg Tn (show 0 ≤ tr M-T by omega))
    omega

theorem cost_large (M : Matrix) (T lam : Int) (c : Colour)
    (Tn : 0 ≤ T) (_ln : 0 ≤ lam) (lm : lam ≤ 37500)
    (v : 0 ≤ variation M T) (lo : 3*T ≤ 2*tr M) (hi : tr M ≤ 6*T) (dT : M c c ≤ T) :
    5*lam*(T*T) ≤ cost M T lam c := by
  unfold cost
  rw [if_neg (by omega)]
  have h := Int.mul_nonneg
    (show 0 ≤ 75000*(tr M-T)-lam*T by
      have x := Int.mul_le_mul_of_nonneg_right lm Tn
      omega)
    (show 0 ≤ 6*T-tr M by omega)
  let K := tr M
  change 0 ≤ (75000*(K-T)-lam*T)*(6*T-K) at h
  change 5*lam*(T*T) ≤ variation M T+75000*((K-T)*(6*T-K))+lam*(T*(K-T))+200000*(T-M c c)
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at h ⊢
  have collect (j : Int) : T*(T*(lam*j))=j*(T*(T*lam)) := by ac_rfl
  simp only [collect] at h ⊢
  omega

end K23.Trace
