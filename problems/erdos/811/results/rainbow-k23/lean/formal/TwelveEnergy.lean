import TenEnergy

namespace K23.DegreeTwelve

abbrev V := Fin 73
abbrev Coloring := V → V → Colour
def count (f : Coloring) (x y : V) := Triangle.agreement f x y
theorem count_pos (f : Coloring) (x y : V) : 0 < count f x y := by
  unfold count Triangle.agreement
  rw [comparison_trace]
  omega

theorem count_sym {f : Coloring} (hf : Balanced 73 12 f) (x y : V) :
    count f x y = count f y x := by
  unfold count Triangle.agreement
  simp only [comparison_swap f x y hf]

def gain (k : Nat) := 4660000*(12-k)+75000*(12-k)^2
def energy := @Trace.comparisonEnergy 73 12 18000000 7660000

theorem energy_sum (f : Coloring) (hf : Balanced 73 12 f) :
    Trace.off (energy f) = 73*72*12000000 := by
  unfold energy
  rw [Trace.comparison_energy_sum _ _ f hf]
  decide

def costs (f : Coloring) (x y : V) : Int :=
  if x ≠ y ∧ 6 ≤ count f x y then (gain (count f x y) : Int) - energy f x y else 0

end K23.DegreeTwelve
