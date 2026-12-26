import K23UniformEndpoints
import K23FiniteClose
import SixteenCheck
import EighteenCheck

namespace K23.GeneralCycles

def endpointTest (t : Nat) (c : Config) : Bool :=
  decide (2 ≤ t ∧ 0 ≤ c.lam ∧ c.lam ≤ 37500 ∧ c.prices.length ≤ t ∧
    ∀ k : Fin t, 0 < c.price k → 4*k.val ≤ 3*t ∧
      c.price k ≤ 5*c.lam*((t:Int)*t) ∧
      c.price k ≤ 152500*(t:Int)*t-125000*t*k.val ∧
      c.price k ≤ 240000*(t:Int)*t-300000*t*k.val)

theorem finite_endpoints {t : Nat} {c : Config} (h : endpointTest t c) :
    Endpoints t c := by
  obtain ⟨ht,ln,lm,sz,bd⟩ := of_decide_eq_true h
  intro f hf avoid
  apply endpoints ht ln lm _ hf avoid
  intro k
  by_cases a : k < t
  · exact bd ⟨k,a⟩
  simp [PriceBound,Config.price,List.getElem?_eq_none (by omega : c.prices.length ≤ k)]

theorem sixteen_endpoints : Endpoints 16 sixteen := finite_endpoints (by native_decide)
theorem eighteen_endpoints : Endpoints 18 eighteen := finite_endpoints (by native_decide)

end K23.GeneralCycles
