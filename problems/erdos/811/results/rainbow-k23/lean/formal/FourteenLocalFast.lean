import FourteenLocal

namespace K23.DegreeFourteen

def maxDiag (M : Table) :=
  max (max (M 0 0) (M 1 1)) (max (max (M 2 2) (M 3 3)) (max (M 4 4) (M 5 5)))

def valueUpper (M : Table) : Int :=
  let A : Trace.Matrix := fun i j => ↑(M i j)
  24500000 + 100000*(Trace.gain A - 2*(Trace.tr A - maxDiag M)) + 8970000*(14-Trace.tr A)

private theorem value_le (M : Table) (d : Colour) : value M d ≤ valueUpper M := by
  have h : M d d ≤ maxDiag M := by
    have casesD : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
      revert d
      decide
    rcases casesD with h|h|h|h|h|h <;> subst d <;> unfold maxDiag <;> omega
  unfold value valueUpper
  dsimp only
  omega

def fastPair (M : Table) (k a b c e g : Nat) :=
  legal M k 2 a && legal M k 3 b && legal M k 4 c && legal M k 5 e && legal M k 6 g &&
    (let v := valueUpper M
     let reward : Int := gain k
     let p := basePrice k + residualCount k + cyclePayment a b c e g
     if 7 ≤ k then decide (v ≤ reward ∧ reward ≤ p) else decide (v ≤ p))

theorem fast_sound {M : Table} {k a b c e g : Nat} (h : fastPair M k a b c e g) :
    inspectPair M k a b c e g := by
  simp only [fastPair,Bool.and_eq_true] at h
  simp only [inspectPair,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨h.1,fun d => ?_⟩
  have t := value_le M d
  by_cases hi : 7 ≤ k
  · have z := of_decide_eq_true (by simpa only [if_pos hi] using h.2 :
      decide (valueUpper M ≤ (gain k : Int) ∧ (gain k : Int) ≤
        basePrice k + residualCount k + cyclePayment a b c e g) = true)
    rw [if_pos hi]
    constructor
    · omega
    · intro _
      omega
  · have z := of_decide_eq_true (by simpa only [if_neg hi] using h.2 :
      decide (valueUpper M ≤ basePrice k + residualCount k + cyclePayment a b c e g) = true)
    rw [if_neg hi]
    constructor
    · omega
    · intro h'
      exact False.elim (hi h')

def fastTest (u v : Quad) :=
  let M := blockPair u v
  let k := u.trace + v.trace
  if 0 < k ∧ k ≤ 6 then
    let a := rate M k 2
    let b := rate M k 3
    let c := rate M k 4
    let e := rate M k 5
    let g := rate M k 6
    fastPair M k a b c e g && fastPair (fun i j => M j i) k a b c e g
  else true

theorem test_of_fast (u v : Quad) (h : fastTest u v) : testPair (blockPair u v) := by
  unfold fastTest at h
  unfold testPair
  rw [block_trace]
  by_cases q : 0 < u.trace + v.trace ∧ u.trace+v.trace ≤ 6
  · simp only [if_pos q,Bool.and_eq_true] at h ⊢
    exact ⟨fast_sound h.1, fast_sound h.2⟩
  · simp [q]

end K23.DegreeFourteen
