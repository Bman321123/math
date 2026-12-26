import K23DegreeSix

namespace K23.DegreeEight
abbrev V := Fin 49
abbrev Coloring := V → V → Colour
def count (f : Coloring) (x y : V) := Triangle.agreement f x y

theorem count_pos (f : Coloring) (x y : V) : 0 < count f x y := by
  unfold count Triangle.agreement
  rw [comparison_trace]
  omega

theorem count_sym {f : Coloring} (hf : Balanced 49 8 f) (x y : V) :
    count f x y = count f y x := by
  unfold count Triangle.agreement
  simp only [comparison_swap f x y hf]

def gain (k : Nat) := 3100000*(8-k)+75000*(8-k)^2

def energy (f : Coloring) (x y : V) : Int :=
  let M := Trace.comparison f x y
  8000000 + 100000*(Trace.gain M - 2*(Trace.tr M - M (f x y) (f x y))) + 5100000*(8-Trace.tr M)

theorem energy_sum (f : Coloring) (hf : Balanced 49 8 f) :
    Trace.off (energy f) = 49*48*4000000 := by
  unfold energy
  rw [Trace.off_add, Trace.off_add, Trace.off_scale, Trace.off_scale, Trace.off_sub,
      Trace.off_sub, Trace.off_scale, Trace.augmented_trace f hf.1 hf.2, Trace.first_moment f hf,
      Trace.off_const, Trace.off_const]
  let s := Trace.off (fun x y : Fin 49 => Trace.tr (Trace.comparison f x y) -
    Trace.comparison f x y (f x y) (f x y))
  change 18816000000 + 100000 * (2*s - 94080 - 2*s) + 5100000 * (18816 - 18816) =
    49*48*4000000
  omega

def costs (f : Coloring) (x y : V) : Int :=
  if x ≠ y ∧ 6 ≤ count f x y then (gain (count f x y) : Int) - energy f x y else 0

end K23.DegreeEight
