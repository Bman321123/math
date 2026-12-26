import K23BlockFlow

namespace K23.TripleBlocks
open GeneralCycles Helly

def single (t k j : Nat) :=
  min (t*t) (limit t * ((2*t-2*k-j+1)/2))

def layer (t k s r j : Nat) : Nat :=
  if j < k then 0 else
  if t ≤ k+j+s then (if t ≤ k+j+r then 0 else single t k j)
  else if t ≤ k+j+r then single t k j else 2*(t*t)

variable {t k s r j : Nat} {M : Table}

private theorem emit {A B : Tri} (ha : A ∈ DegreeSix.triples)
    (h : ∀ i l, (directed t k s (M i l) (M l i) (arc A i l) ∧ arc B i l = false) ∨
      (directed t k r (M i l) (M l i) (arc B i l) ∧ arc A i l = false))
    (on : t ≤ k+j+s) (kj : k ≤ j) (off : ¬ t ≤ k+j+r) : legal t M k j (single t k j) := by
  have le : single t k j ≤ t*t := Nat.min_le_left ..
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.any_eq_true]
  refine ⟨⟨by omega,fun _ => kj,by omega⟩,Or.inr ⟨A,ha,?_,?_⟩⟩
  · apply decide_eq_true
    intro i l act
    have d := h i l
    unfold directed at d
    rcases d with ⟨(e|e),_⟩|⟨(e|e),_⟩ <;> first | exact e.1 | omega
  · intro i l a
    have d := h i l
    unfold directed at d
    have g : 2*t ≤ 2*M i l + 2*k + j := by
      simp only [a,Bool.true_eq_false,false_and,and_false,or_false,false_or] at d
      omega
    exact Nat.le_trans (Nat.min_le_right ..) (Nat.mul_le_mul_left _ (by omega))

theorem legal_layer (h : Flow t k s r M) (hj : 2*j < t) :
    legal t M k j (layer t k s r j) := by
  obtain ⟨A,ha,B,hb,d⟩ := h
  have z : legal t M k j 0 := by
    simp [legal]
  unfold layer
  by_cases l : j < k
  · rwa [if_pos l]
  rw [if_neg l]
  by_cases a : t ≤ k+j+s
  · rw [if_pos a]
    split
    · exact z
    · exact emit ha d a (by omega) (by assumption)
  rw [if_neg a]
  by_cases b : t ≤ k+j+r
  · rw [if_pos b]
    exact emit hb (fun i l => (d i l).symm) b (by omega) a
  rw [if_neg b]
  have diff (i l) : k+j+M i l < t+M l i := by
    have g := d i l
    unfold directed at g
    omega
  have q : quiet t M k j := by
    apply decide_eq_true
    intro i l
    have x := diff i l
    have y := diff l i
    unfold DegreeSix.skew
    omega
  simp [legal,q,show k ≤ j by omega]

end K23.TripleBlocks
