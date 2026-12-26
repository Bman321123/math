import K23Estimates
import K23FixedSound

namespace K23.DegreeSix
open Trace

def endpointOffset (k : Int) : Int :=
  if k < 6 then 6500000*k - 109*Six.D + 250000*k*(6-k)
  else (24*k-214)*Six.D + (k-6)*(9930000-k*Six.D)

def rawTable {n : Nat} (f : Fin n → Fin n → Colour) (x y : Fin n) : Trace.Matrix :=
  fun i j => ↑(rawCount f x y i j)

theorem aug {n : Nat} (f : Fin n → Fin n → Colour) (x y : Fin n) (i j : Colour) :
    Trace.comparison f x y i j = rawTable f x y i j +
      if f x y = i ∧ f x y = j then 1 else 0 := by
  rw [sameEntries]
  by_cases h : f x y = i
  · subst i; by_cases h : f x y = j <;> simp [K23.comparison,rawTable,h]
  · simp [K23.comparison,rawTable,h]

private theorem sumPoint (c : Colour) (g : Trace.Matrix) :
    pairs palette (fun i j => if c = i ∧ c = j then g i j else 0) = g c c := by
  unfold pairs
  rw [←Trace.delta c (fun i => g i c)]
  congr 1
  funext i
  by_cases e : c = i
  · subst i
    simpa only [true_and,if_true] using Trace.delta c (g c)
  · simp [e,Trace.zero]

theorem norm_aug {n : Nat} (f : Fin n → Fin n → Colour) (x y : Fin n) :
    norm (Trace.comparison f x y) = Wedge.rawNorm f x y + 2 * rawTable f x y (f x y) (f x y) + 1 := by
  unfold norm
  let A := rawTable f x y
  have e (i j : Colour) : Trace.comparison f x y i j * Trace.comparison f x y i j =
      A i j * A i j + if f x y = i ∧ f x y = j then 2 * A i j + 1 else 0 := by
    rw [aug]
    change (A i j + _) * (A i j + _) = _
    split
    · simp [Int.mul_add,Int.add_mul]; omega
    · simp
  simp only [e,pairs,Trace.add]
  have q := sumPoint (f x y) (fun i j => 2*A i j+1)
  unfold pairs at q
  rw [q]
  change Wedge.rawNorm f x y + (2 * A (f x y) (f x y) + 1) = _
  change Wedge.rawNorm f x y + (2 * A (f x y) (f x y) + 1) = Wedge.rawNorm f x y + 2 * A (f x y) (f x y) + 1
  omega

theorem costs_eq_scaled {f : Coloring} {x y : V} (xy : x ≠ y)
    (lo : 4 ≤ count f x y) (hi : count f x y ≤ 9) :
    10 * costs f x y = Six.D * Wedge.rawNorm f x y + endpointOffset (count f x y) := by
  have diag : Trace.comparison f x y (f x y) (f x y) = rawTable f x y (f x y) (f x y) + 1 := by
    rw [aug]; simp
  unfold costs Trace.energy Trace.gain
  rw [if_pos ⟨xy,lo⟩]
  dsimp only
  rw [trace_count,norm_aug,diag]
  have h : count f x y = 4 ∨ count f x y = 5 ∨ count f x y = 6 ∨
      count f x y = 7 ∨ count f x y = 8 ∨ count f x y = 9 := by omega
  rcases h with h|h|h|h|h|h <;> rw [h] <;> simp [gain,endpointOffset,Six.D] <;> omega

private theorem total_cast (g : Colour → Nat) :
    total palette (fun i => (g i : Int)) = (sumSix g : Int) := by
  unfold palette total sumSix
  induction List.finRange 6 with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]

private theorem raw_mass (f : Coloring) (x y : V) (hf : Balanced 37 6 f) (xy : x ≠ y) :
    pairs palette (rawTable f x y) = 35 := by
  have row (i : Colour) : total palette (Trace.comparison f x y i) = 6 := by
    change total palette (fun j => Trace.comparison f x y i j) = 6
    simp only [sameEntries,total_cast,comparison_row f x y xy hf]
    rfl
  have all : pairs palette (Trace.comparison f x y) = 36 := by
    simp only [pairs,row]; rfl
  change (total palette fun i => total palette fun j => Trace.comparison f x y i j) = 36 at all
  simp only [aug,Trace.add] at all
  have q := sumPoint (f x y) (fun _ _ => 1)
  unfold pairs at q
  rw [q] at all
  unfold pairs
  omega

private theorem sum_even {α : Type} (s : List α) (g : α → Int)
    (h : ∀ x, g x % 2 = 0) : total s g % 2 = 0 := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    change (g a + total as g) % 2 = 0
    have := h a
    omega

private theorem square_even (a : Int) : (a*a-a) % 2 = 0 := by
  have e : a%2 = 0 ∨ a%2 = 1 := by omega
  rw [Int.sub_emod,Int.mul_emod a a 2]
  rcases e with e|e <;> rw [e] <;> decide

theorem rawNorm_odd (f : Coloring) (x y : V) (hf : Balanced 37 6 f) (xy : x ≠ y) :
    Wedge.rawNorm f x y % 2 = 1 := by
  let A := rawTable f x y
  have h : pairs palette (fun i j => A i j * A i j - A i j) % 2 = 0 :=
    sum_even _ _ (fun _ => sum_even _ _ fun _ => square_even _)
  simp only [pairs,Trace.sub] at h
  change (Wedge.rawNorm f x y - pairs palette A) % 2 = 0 at h
  rw [raw_mass f x y hf xy] at h
  omega

theorem round_odd {n bound : Int} (odd : n % 2 = 1) (lower : bound ≤ Six.D * n) :
    1 - 2 * ((Six.D - bound) / (2*Six.D)) ≤ n := by
  unfold Six.D at *
  omega

theorem normal_offset {k l : Int} (lo : 4 ≤ k) (hi : k ≤ 9)
    (nl : 0 ≤ l) (cap : k < 6 → 2*l ≤ 35*Six.D) :
    214*Six.D - 24*Six.D*k + (k-6)*l + endpointOffset k ≥ 0 := by
  have h : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases h with h|h|h|h|h|h <;> subst k <;>
    simp [endpointOffset,Six.D] at * <;> omega

end K23.DegreeSix
