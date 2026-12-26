import K23GridFinal
import K23Midrange
import K23FiniteEndpoints
import FourteenWeight
import TwelveWeight
import TenWeight
import K23FiveConclusion
import K23DegreeSix
import K23Twins
import K23Endpoints

/-! The sharp colour degree for a rainbow K₂,₃ in a balanced six-colouring. -/
namespace K23

def Forced (t : Nat) : Prop :=
  ∀ f : Fin (6*t+1) → Fin (6*t+1) → Colour, Balanced (6*t+1) t f → Rainbow f

def SharpThreshold : Prop := (¬ Forced 4) ∧ ∀ t, 6 ≤ t → Forced t

theorem lower : ¬ Forced 4 := by
  obtain ⟨f,hf,h⟩ := order25
  exact fun H => h (H f hf)

open Trace in
theorem parity {t : Nat} (f : Fin (6*t+1) → Fin (6*t+1) → Colour)
    (hf : Balanced (6*t+1) t f) : t % 2 = 0 := by
  let xs := List.finRange (6*t+1)
  let a := fun x y => if x < y then edge f 0 x y else 0
  have splitEdge (x y) : edge f 0 x y = a x y + a y x := by
    have sym : edge f 0 x y = edge f 0 y x := by
      unfold edge
      rw [hf.1 x y]
      simp [ne_comm]
    rcases (show x < y ∨ x = y ∨ y < x by omega) with h|h|h
    · simp [a,h,show ¬y < x by omega]
    · subst y; simp [a,edge]
    · simp [a,h,show ¬x < y by omega,sym]
  have eq : pairs xs (edge f 0) = pairs xs a + pairs xs a := by
    unfold pairs
    have expand (x : Fin (6*t+1)) :
        total xs (edge f 0 x) = total xs (a x) + total xs (fun y => a y x) := by
      rw [← add]
      exact congrArg (total xs) (funext (splitEdge x))
    simp only [expand,add]
    rw [swap xs xs a]
  have count : pairs xs (edge f 0) = ((6: Int)*t+1)*t := by
    simp [pairs,xs,row_sum f hf,constant]
  rw [count,Int.add_mul,Int.one_mul,Int.mul_assoc] at eq
  omega

theorem odd {t : Nat} (h : t % 2 ≠ 0) : Forced t := by
  intro f hf
  exact False.elim (h (parity f hf))

theorem forced_six : Forced 6 := DegreeSix.degree_six

theorem forced_eight : Forced 8 := DegreeEight.degree_eight

theorem forced_ten : Forced 10 := DegreeTen.degree_ten

theorem forced_twelve : Forced 12 := DegreeTwelve.degree_twelve

theorem forced_fourteen : Forced 14 := DegreeFourteen.degree_fourteen

open GeneralCycles in
theorem forced_sixteen : Forced 16 := finish sixteen_table sixteen_numeric sixteen_endpoints

open GeneralCycles in
theorem forced_eighteen : Forced 18 := finish eighteen_table eighteen_numeric eighteen_endpoints

theorem reduction
    (higher : ∀ t, t % 2 = 0 → 20 ≤ t → Forced t) : SharpThreshold := by
  refine ⟨lower, ?_⟩
  intro t ht
  by_cases h : t % 2 = 0
  · by_cases h6 : t = 6
    · subst t
      exact forced_six
    · by_cases h8 : t = 8
      · subst t
        exact forced_eight
      · by_cases h10 : t = 10
        · subst t
          exact forced_ten
        · by_cases h12 : t = 12
          · subst t
            exact forced_twelve
          · by_cases h14 : t = 14
            · subst t
              exact forced_fourteen
            · by_cases h16 : t = 16
              · subst t
                exact forced_sixteen
              · by_cases h18 : t = 18
                · subst t
                  exact forced_eighteen
                · exact higher t h (by omega)
  · exact odd h

theorem forced_from_twenty (t : Nat) (even : t % 2 = 0) (ht : 20 ≤ t) : Forced t := by
  by_cases h : t < 42
  · exact GeneralCycles.midrange t even ht h
  · exact Grid.large t (by omega)

theorem sharp_threshold : SharpThreshold := reduction forced_from_twenty

theorem forced_all (t : Nat) (ht : 6 ≤ t) : Forced t := sharp_threshold.2 t ht

end K23
