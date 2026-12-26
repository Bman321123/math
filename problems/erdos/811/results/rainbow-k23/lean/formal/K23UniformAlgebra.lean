import K23UniformData

namespace K23.UniformEndpoint

theorem interpolate (A B T J p : Int) (tn : 0 ≤ T) (jn : 0 ≤ J) (hi : 4*J ≤ 3*T)
    (a : 1525000000000 ≤ A) (b : 1800000000000 ≤ 2*A-B) (c : 600000000000 ≤ 4*A-3*B)
    (p1 : p ≤ 152500*T*T-125000*T*J) (p2 : p ≤ 240000*T*T-300000*T*J) :
    10000000*p ≤ T*(T*A-J*B) := by
  have tt (x : Int) : T*(T*x) = x*(T*T) := by ac_rfl
  have tj (x : Int) : T*(J*x) = x*(T*J) := by ac_rfl
  have ax (x y : Int) : A*(x*y) = x*(A*y) := by ac_rfl
  have bx (x y : Int) : B*(x*y) = x*(B*y) := by ac_rfl
  have aux : 10000000*p ≤ T*(T*A-J*B) := by
    rw [Int.mul_sub,← Int.mul_assoc,← Int.mul_assoc]
    by_cases h : 2*J ≤ T
    · have h1 := Int.mul_le_mul_of_nonneg_left a (Int.mul_nonneg tn (show 0 ≤ T-2*J by omega))
      have h2 := Int.mul_le_mul_of_nonneg_left b (Int.mul_nonneg tn jn)
      simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at h1 h2 p1 ⊢
      simp only [tt,tj] at *
      simp only [ax,bx] at h1 h2 ⊢
      omega
    · have h1 := Int.mul_le_mul_of_nonneg_left b (Int.mul_nonneg tn (show 0 ≤ 3*T-4*J by omega))
      have h2 := Int.mul_le_mul_of_nonneg_left c (Int.mul_nonneg tn (show 0 ≤ 2*J-T by omega))
      simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at h1 h2 p2 ⊢
      simp only [tt,tj] at *
      simp only [ax,bx] at h1 h2 ⊢
      omega
  exact aux

theorem combine (T J K N M L R A B Q S C p : Int)
    (tn : 0 ≤ T)
    (h : T*M ≤ A*J+B*J+(2*Q+(3250000-L+R)*K))
    (dot : 2*T*1000000*Q ≤ 1000000*1000000*N+(T*T)*S)
    (cost : 1000000*N + T*((3250000-L+R)*K) - 5500000*(T*T) +
      L*(T*T) - 2*(R*(T*T)) ≤ 10*C)
    (price : 10000000*p ≤ T*(T*(1000000*(M+L-2*R)-S-5500000*1000000)-J*(1000000*(A+B)))) :
    p ≤ C := by
  have d := Int.mul_le_mul_of_nonneg_left h tn
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at d dot cost price
  have tt (x : Int) : T*(T*x) = x*(T*T) := by ac_rfl
  have tj (x : Int) : T*(J*x) = x*(T*J) := by ac_rfl
  have tq (x : Int) : T*(Q*x) = x*(T*Q) := by ac_rfl
  have tk (x : Int) : T*(K*x) = x*(T*K) := by ac_rfl
  have pull (a x y : Int) : (a*x)*y = x*(a*y) := by ac_rfl
  simp only [tt,tj,tq,tk] at d dot cost price
  simp only [pull M,pull L,pull R,pull A,pull B] at price cost
  omega

end K23.UniformEndpoint
