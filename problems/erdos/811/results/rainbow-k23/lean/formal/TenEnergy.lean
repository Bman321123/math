import K23Triangle
import K23Energy

namespace K23.Trace

def comparisonEnergy {n : Nat} (t : Nat) (base slope : Int)
    (f : Fin n → Fin n → Colour) (x y : Fin n) : Int :=
  let M := comparison f x y
  base + 100000*(gain M - 2*(tr M - M (f x y) (f x y))) + slope*((t:Int)-tr M)

theorem comparison_energy_sum {n t : Nat} (base slope : Int)
    (f : Fin n → Fin n → Colour) (hf : Balanced n t f) :
    off (comparisonEnergy t base slope f) =
      (n:Int)*n*base - n*base - 100000*(n*(30*(t:Int)*t)) +
        slope*((n:Int)*(n*t)-n*t-((n:Int)*(6*((t:Int)*t)+n)-n*(6*t+1))) := by
  unfold comparisonEnergy
  rw [off_add,off_add,off_scale,off_scale,off_sub,off_sub,off_scale,
    augmented_trace f hf.1 hf.2,first_moment f hf,off_const,off_const]
  let s := off (fun (x y : Fin n) => tr (comparison f x y) - comparison f x y (f x y) (f x y))
  change (n:Int)*(n*base) - n*base +
    100000*(2*s-(n*(30*(t:Int)*t))-2*s) +
      slope*((n:Int)*(n*t)-n*t-((n:Int)*(6*((t:Int)*t)+n)-n*(6*t+1))) = _
  rw [Int.mul_assoc (n:Int) n base]
  omega

end K23.Trace

namespace K23.DegreeTen

abbrev V := Fin 61
abbrev Coloring := V → V → Colour
def count (f : Coloring) (x y : V) := Triangle.agreement f x y
theorem count_pos (f : Coloring) (x y : V) : 0 < count f x y := by
  unfold count Triangle.agreement
  rw [comparison_trace]
  omega

theorem count_sym {f : Coloring} (hf : Balanced 61 10 f) (x y : V) :
    count f x y = count f y x := by
  unfold count Triangle.agreement
  simp only [comparison_swap f x y hf]

def gain (k : Nat) := 3900000*(10-k)+75000*(10-k)^2
def energy := @Trace.comparisonEnergy 61 10 12500000 6400000

theorem energy_sum (f : Coloring) (hf : Balanced 61 10 f) :
    Trace.off (energy f) = 61*60*7500000 := by
  unfold energy
  rw [Trace.comparison_energy_sum _ _ f hf]
  decide

def costs (f : Coloring) (x y : V) : Int :=
  if x ≠ y ∧ 6 ≤ count f x y then (gain (count f x y) : Int) - energy f x y else 0

end K23.DegreeTen
