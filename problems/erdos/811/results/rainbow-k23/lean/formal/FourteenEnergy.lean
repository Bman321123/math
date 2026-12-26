import TenEnergy

namespace K23.DegreeFourteen

abbrev V := Fin 85
abbrev Coloring := V → V → Colour
def count (f : Coloring) (x y : V) := Triangle.agreement f x y
theorem count_pos (f : Coloring) (x y : V) : 0 < count f x y := by
  unfold count Triangle.agreement
  rw [comparison_trace]
  omega

theorem count_sym {f : Coloring} (hf : Balanced 85 14 f) (x y : V) :
    count f x y = count f y x := by
  unfold count Triangle.agreement
  simp only [comparison_swap f x y hf]

def gain (k : Nat) := 5470000*(14-k)+75000*(14-k)^2
def energy := @Trace.comparisonEnergy 85 14 24500000 8970000

theorem energy_sum (f : Coloring) (hf : Balanced 85 14 f) :
    Trace.off (energy f) = 85*84*17500000 := by
  unfold energy
  rw [Trace.comparison_energy_sum _ _ f hf]
  decide

def costs (f : Coloring) (x y : V) : Int :=
  if x ≠ y ∧ 7 ≤ count f x y then (gain (count f x y) : Int) - energy f x y else 0

end K23.DegreeFourteen
