import K23Trace

namespace K23.WeightedCuts

structure Mixture (P a b c d e f : Int) where
  s₀ : Int
  s₁ : Int
  s₂ : Int
  s₃ : Int
  x : Int
  y : Int
  z : Int
  nonneg : 0 ≤ s₀ ∧ 0 ≤ s₁ ∧ 0 ≤ s₂ ∧ 0 ≤ s₃ ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z
  sum : s₀+s₁+s₂+s₃+x+y+z = P
  cover : s₂+s₃+x ≤ a ∧ s₁+s₃+y ≤ b ∧ s₁+s₂+z ≤ c ∧
    s₀+s₃+z ≤ d ∧ s₀+s₂+y ≤ e ∧ s₀+s₁+x ≤ f

/-- Here a through f are the six deficits in lexicographic edge order.
    The singleton cuts leave a triangle uncovered. Each balanced cut
    leaves one pair of opposite edges uncovered. -/
theorem mixture {P a b c d e f : Int} (hp : 0 ≤ P)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (t₁ : P ≤ a+b+d) (t₂ : P ≤ a+c+e) (t₃ : P ≤ b+c+f) (t₄ : P ≤ d+e+f) :
    Nonempty (Mixture P a b c d e f) := by
  by_cases enough : P ≤ min a f + min b e + min c d
  · let x := min P (min a f)
    let y := min (P-x) (min b e)
    let z := P-x-y
    exact ⟨⟨0,0,0,0,x,y,z,
      by unfold x y z; omega,by unfold z; omega, by unfold x y z; omega⟩⟩
  by_cases af : a ≤ f <;> by_cases be : b ≤ e <;> by_cases cd : c ≤ d
  · exact ⟨⟨P-a-b-c,0,0,0,a,b,c,by omega,by omega,by omega⟩⟩
  · omega
  · omega
  · exact ⟨⟨0,P-a-e-d,0,0,a,e,d,by omega,by omega,by omega⟩⟩
  · omega
  · exact ⟨⟨0,0,P-f-b-d,0,f,b,d,by omega,by omega,by omega⟩⟩
  · exact ⟨⟨0,0,0,P-f-e-c,f,e,c,by omega,by omega,by omega⟩⟩
  · omega

private theorem cut_product (l r N : Int) (h : l+r=N) : 4*(l*r) ≤ N*N := by
  let d := l-r
  have n : 0 ≤ d*d := by
    rcases Int.le_total 0 d with e|e
    · exact Int.mul_nonneg e e
    · have a := Int.mul_nonneg (Int.neg_nonneg_of_nonpos e) (Int.neg_nonneg_of_nonpos e)
      simpa only [Int.neg_mul_neg] using a
  unfold d at n
  rw [←h]
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm] at n ⊢
  omega

/-- The weighted sum on the six edges of a four-vertex clique is at most
    one quarter of the square of the total vertex mass, times the cap. -/
theorem bound {P a b c d e f p q r s : Int}
    (hp : 0 ≤ P) (ha : a ≤ P) (hb : b ≤ P) (hc : c ≤ P)
    (hd : d ≤ P) (he : e ≤ P) (hf : f ≤ P)
    (t₁ : a+b+d ≤ 2*P) (t₂ : a+c+e ≤ 2*P) (t₃ : b+c+f ≤ 2*P) (t₄ : d+e+f ≤ 2*P)
    (np : 0 ≤ p) (nq : 0 ≤ q) (nr : 0 ≤ r) (ns : 0 ≤ s) :
    4*(a*(p*q)+b*(p*r)+c*(p*s)+d*(q*r)+e*(q*s)+f*(r*s)) ≤ P*((p+q+r+s)*(p+q+r+s)) := by
  obtain ⟨⟨s₀,s₁,s₂,s₃,x,y,z,h,hs,cover⟩⟩ :=
    mixture (a := P-a) (b := P-b) (c := P-c) (d := P-d) (e := P-e) (f := P-f)
      hp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  obtain ⟨n₀,n₁,n₂,n₃,nx,ny,nz⟩ := h
  obtain ⟨ca,cb,cc,cd,ce,cf⟩ := cover
  have A := Int.mul_le_mul_of_nonneg_right (show a ≤ s₀+s₁+y+z by omega) (Int.mul_nonneg np nq)
  have B := Int.mul_le_mul_of_nonneg_right (show b ≤ s₀+s₂+x+z by omega) (Int.mul_nonneg np nr)
  have C := Int.mul_le_mul_of_nonneg_right (show c ≤ s₀+s₃+x+y by omega) (Int.mul_nonneg np ns)
  have D := Int.mul_le_mul_of_nonneg_right (show d ≤ s₁+s₂+x+y by omega) (Int.mul_nonneg nq nr)
  have E := Int.mul_le_mul_of_nonneg_right (show e ≤ s₁+s₃+x+z by omega) (Int.mul_nonneg nq ns)
  have F := Int.mul_le_mul_of_nonneg_right (show f ≤ s₂+s₃+y+z by omega) (Int.mul_nonneg nr ns)
  let N := p+q+r+s
  let c₀ := s₀*(p*(q+r+s))
  let c₁ := s₁*(q*(p+r+s))
  let c₂ := s₂*(r*(p+q+s))
  let c₃ := s₃*(s*(p+q+r))
  let cx := x*((p+q)*(r+s))
  let cy := y*((p+r)*(q+s))
  let cz := z*((p+s)*(q+r))
  have partition (l r w : Int) (sum : l+r = N) (non : 0 ≤ w) :
      4*(w*(l*r)) ≤ w*(N*N) := by
    rw [show 4*(w*(l*r)) = w*(4*(l*r)) by ac_rfl]
    exact Int.mul_le_mul_of_nonneg_left (cut_product l r N sum) non
  have b₀ : 4*c₀ ≤ s₀*(N*N) := partition _ _ _ (by unfold N; omega) n₀
  have b₁ : 4*c₁ ≤ s₁*(N*N) := partition _ _ _ (by unfold N; omega) n₁
  have b₂ : 4*c₂ ≤ s₂*(N*N) := partition _ _ _ (by unfold N; omega) n₂
  have b₃ : 4*c₃ ≤ s₃*(N*N) := partition _ _ _ (by unfold N; omega) n₃
  have bx : 4*cx ≤ x*(N*N) := partition _ _ _ (by unfold N; omega) nx
  have byy : 4*cy ≤ y*(N*N) := partition _ _ _ (by unfold N; omega) ny
  have bz : 4*cz ≤ z*(N*N) := partition _ _ _ (by unfold N; omega) nz
  have upper : 4*(c₀+c₁+c₂+c₃+cx+cy+cz) ≤ P*(N*N) := by
    rw [←hs]
    simp only [Int.mul_add,Int.add_mul]
    omega
  have lower : a*(p*q)+b*(p*r)+c*(p*s)+d*(q*r)+e*(q*s)+f*(r*s) ≤ c₀+c₁+c₂+c₃+cx+cy+cz := by
    unfold c₀ c₁ c₂ c₃ cx cy cz
    simp only [Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at A B C D E F ⊢
    omega
  change _ ≤ P*(N*N)
  omega

end K23.WeightedCuts
