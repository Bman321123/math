import EightEnvelope
import K23Local

namespace K23.DegreeEight
open Wedge EightEndpoint
def CanRaise (f : Coloring) (x y : V) :=
  ∀ i j, count f x y + DegreeSix.skew (comparison f x y i j) (comparison f x y j i) < 7

private theorem charge_bias (f : Coloring) (x y : V) (i j : Colour) (s : Int) :
    charge f x y (fun a b => biasArc a b i j s) =
      s * ((comparison f x y i j : Int) - comparison f x y j i) := by
  unfold biasArc
  rw [charge_sub]
  have eq (i j : Colour) :
      (fun a b : Colour => if a=i ∧ b=j then s else 0) =
      (fun a b : Colour => s * (if a=i ∧ b=j then 1 else 0)) := by
    funext a b
    split <;> simp
  rw [eq i j, eq j i, charge_scale, charge_scale, charge_point, charge_point, Int.mul_sub]

private theorem biasEstimate {f : Coloring} {x y : V} (h : CanRaise f x y)
    (i j : Colour) (s : Int) :
    s * ((comparison f x y i j : Int) - comparison f x y j i) ≤
      (s.natAbs : Int) * (6 - (count f x y : Int)) := by
  let k : Int := 6 - (count f x y : Int)
  let d : Int := (comparison f x y i j : Int) - comparison f x y j i
  have b := h i j
  unfold DegreeSix.skew at b
  have pos : 0 ≤ k := by unfold k; omega
  have lo : -k ≤ d := by unfold k d; omega
  have hi : d ≤ k := by unfold k d; omega
  by_cases p : 0 ≤ s
  · rw [Int.natAbs_of_nonneg p]
    exact Int.mul_le_mul_of_nonneg_left hi p
  · have pp : 0 ≤ -s := by omega
    have m : -d ≤ k := by omega
    have B := Int.mul_le_mul_of_nonneg_left m pp
    rw [Int.neg_mul_neg] at B
    have z := Int.natAbs_of_nonneg pp
    rw [Int.natAbs_neg] at z
    rw [z]
    exact B

private theorem sumBias {f : Coloring} {x y : V} (h : CanRaise f x y)
    {u a b : Int} (up : 0 < u) (lim : a.natAbs + b.natAbs ≤ u.toNat) :
    u*(count f x y : Int) +
      a*((comparison f x y 1 2 : Int)-comparison f x y 2 1) +
      b*((comparison f x y 3 4 : Int)-comparison f x y 4 3) ≤ 6*u := by
  have x₁ := biasEstimate h 1 2 a
  have x₂ := biasEstimate h 3 4 b
  have k : 0 ≤ 6 - (count f x y : Int) := by have := h 0 0; omega
  have q : (a.natAbs : Int) + b.natAbs ≤ u := by omega
  have m := Int.mul_le_mul_of_nonneg_right q k
  simp only [Int.add_mul,Int.mul_sub,Int.mul_comm] at x₁ x₂ m ⊢
  omega

theorem bias_excludes {f : Coloring} (hf : Balanced 49 8 f) {x y z : V}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {d : Triangle.Branch} (rd : realized f x y z d)
    {right : Bool} (ok : bias d right)
    (a : count f x y ≤ 4) (b : count f x z ≤ 4) :
    ¬ (if right then CanRaise f x z else CanRaise f x y) := by
  intro boost
  obtain ⟨w,_,h⟩ := List.any_eq_true.mp ok
  simp only [biasGood,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hs,ms,hu,hv,side⟩,cert⟩ := h
  have H := applyDual f hf xy xz yz rd cert
  unfold biasU biasV Wedge.diag at H
  simp only [charge_add,charge_diag,charge_bias,charge_zero,Int.add_zero,ms] at H
  have cnt (x y : V) : count f x y = sumSix (fun u => comparison f x y u u) := rfl
  simp only [←cnt] at H
  cases right <;> simp only [if_false,if_true,Bool.false_eq_true] at side boost
  · obtain ⟨z₀,z₁,pos,lim⟩ := side
    have sum := sumBias boost pos lim
    have bv := Int.mul_le_mul_of_nonneg_left (show (count f x z : Int) ≤ 4 by omega) hv
    simp only [z₀,z₁,Int.zero_mul,Int.add_zero] at H
    simp only [Int.mul_add,Int.mul_comm] at H sum bv
    omega
  · obtain ⟨z₀,z₁,pos,lim⟩ := side
    have sum := sumBias boost pos lim
    have au := Int.mul_le_mul_of_nonneg_left (show (count f x y : Int) ≤ 4 by omega) hu
    simp only [z₀,z₁,Int.zero_mul,Int.add_zero] at H
    simp only [Int.mul_add,Int.mul_comm] at H sum au
    omega

end K23.DegreeEight
