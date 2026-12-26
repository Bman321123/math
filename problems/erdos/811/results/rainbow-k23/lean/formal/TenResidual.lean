import TenLocal

namespace K23.DegreeTen

def residualCap : Nat := 11560000

private theorem residual_finite : ∀ a b c : Fin 10,
    0 ≤ residualCount a.val ∧ residualCount a.val ≤ residualCap ∧
    (22 ≤ a.val + b.val + c.val →
      residualCount a.val + residualCount b.val + residualCount c.val ≤ 2 * (residualCap : Int)) := by
  native_decide

theorem residual_zero (k : Nat) (h : 10 ≤ k) : residualCount k = 0 := by
  unfold residualCount
  rw [getElem?_neg] <;> first | rfl | (change ¬ k < 10; omega)

theorem residual_range (k : Nat) : 0 ≤ residualCount k ∧ residualCount k ≤ residualCap := by
  by_cases h : k < 10
  · exact ⟨(residual_finite ⟨k,h⟩ 0 0).1,(residual_finite ⟨k,h⟩ 0 0).2.1⟩
  · rw [residual_zero k (by omega)]
    decide

theorem residual_triangle {f : Coloring} (hf : Balanced 61 10 f) (avoid : ¬ Rainbow f)
    {x y z : V} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : count f x y < 10) (b : count f x z < 10) (c : count f y z < 10) :
    residual f x y + residual f x z + residual f y z ≤ 2 * (residualCap : Int) := by
  have s : 22 ≤ count f x y + count f x z + count f y z :=
    Triangle.low_triangle f hf (by decide) avoid x y z xy xz yz a b c
  exact (residual_finite ⟨_,a⟩ ⟨_,b⟩ ⟨_,c⟩).2.2 s

end K23.DegreeTen
