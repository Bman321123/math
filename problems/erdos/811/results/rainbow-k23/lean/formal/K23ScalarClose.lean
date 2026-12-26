import K23ScalarBridge
import K23FiniteEndpoints

namespace K23.GeneralCycles
open TripleBlocks BinarySplits
variable {t : Nat} {c : Config}

def scalarTest (t : Nat) (c : Config) : Bool :=
  (List.range t).all fun k => if 0 < k ∧ 2*k < t then
    (List.range (t+1)).all fun s => (List.range (t+1)).all fun r =>
      decide (reward t c.lam k ≤ c.price k + c.res k +
        pay (layer t k s r) c.layers + 150000*(sq s+sq r))
    else true

theorem scalar_of_test (h : scalarTest t c) : Scalar t c.lam c.price c.res c.layers := by
  intro k s r pos low hs hr
  have a := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  simp only [if_pos (And.intro pos low),List.all_eq_true,List.mem_range,decide_eq_true_eq] at a
  exact a s (by omega) r (by omega)

theorem finish_scalar {cap : Nat} {P : Int} (tab : scalarTest t c) (num : numeric t c cap P)
    (ep : Endpoints t c) (f : Colouring t) (hf : Balanced (6*t+1) t f) : Rainbow f := by
  obtain ⟨ht,ln,hp,pl,sl,lev,bd,tri,strict⟩ := of_decide_eq_true num
  have zero (k : Nat) (h : t ≤ k) : c.price k = 0 ∧ c.res k = 0 := by
    unfold Config.price Config.res
    rw [List.getElem?_eq_none (by omega : c.prices.length ≤ k),
      List.getElem?_eq_none (by omega : c.scores.length ≤ k)]
    exact ⟨rfl,rfl⟩
  have bounds (k : Nat) : 0 ≤ c.price k ∧ c.price k ≤ cap ∧ c.res k ≤ P ∧
      (0 < k → t ≤ 2*k → reward t c.lam k ≤ c.price k + c.res k) := by
    by_cases h : k < t
    · exact bd ⟨k,h⟩
    obtain ⟨a,b⟩ := zero k (by omega)
    simp [a,b,reward,h,hp]
  apply Classical.byContradiction
  intro avoid
  have weight := low_score_bound hf ht avoid c.res P hp (fun k => (bounds k).2.2.1)
    (fun k h => (zero k h).2) (fun a b d ha hb hd => tri ⟨a,ha⟩ ⟨b,hb⟩ ⟨d,hd⟩)
  refine close hf ht avoid ln lev (price := c.price) (residual := c.res) (cap := cap)
    (fun k => ⟨(bounds k).1,(bounds k).2.1⟩) ?_ weight
    (scalar_both hf avoid lev (scalar_of_test tab) (fun k => (bounds k).2.2.2)) strict
  intro x y z xz xy zy
  rw [count_sym hf x y,count_sym hf z y]
  exact ep f hf avoid y x z xz xy.symm zy.symm

end K23.GeneralCycles
