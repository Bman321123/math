import K23FinitePaid
import K23LowWeights

namespace K23.GeneralCycles
open BinarySplits (Colouring)
variable {t : Nat} {c : Config}

def Endpoints (t : Nat) (c : Config) : Prop :=
  ∀ f : Colouring t, Balanced (6*t+1) t f → ¬Rainbow f →
    ∀ x y z, y ≠ z → x ≠ y → x ≠ z →
      min (c.price (count f x y)) (c.price (count f x z)) ≤ costs c.lam f y z

def numeric (t : Nat) (c : Config) (cap : Nat) (P : Int) : Bool :=
  decide (2 ≤ t ∧ 0 ≤ c.lam ∧ 0 ≤ P ∧ c.prices.length ≤ t ∧ c.scores.length ≤ t ∧
    (∀ p ∈ c.layers, 2*p.1 < t) ∧
    (∀ k : Fin t, 0 ≤ c.price k ∧ c.price k ≤ cap ∧ c.res k ≤ P ∧
      (0 < k.val → t ≤ 2*k.val → reward t c.lam k ≤ c.price k + c.res k)) ∧
    (∀ i j k : Fin t, 2*t+2 ≤ i.val+j.val+k.val → c.res i+c.res j+c.res k ≤ 2*P) ∧
    P*(((6*t+1:Nat):Int)*↑(6*t+1:Nat))+2*(((6*t+1:Nat):Int)*cap+budget t c.layers) <
      2*(((6*t+1:Nat):Int)*(6*t)*(125000*((t:Int)*t)-500000*t)))

theorem finish {cap : Nat} {P : Int} (tab : checkTable t c) (num : numeric t c cap P)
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
    (paid_both tab (fun k => (bounds k).2.2.2) hf avoid) strict
  intro x y z xz xy zy
  rw [count_sym hf x y,count_sym hf z y]
  exact ep f hf avoid y x z xz xy.symm zy.symm

theorem sixteen_numeric : numeric 16 sixteen 37120000 37004480 := by native_decide
theorem eighteen_numeric : numeric 18 eighteen 46980000 48296000 := by native_decide

end K23.GeneralCycles
