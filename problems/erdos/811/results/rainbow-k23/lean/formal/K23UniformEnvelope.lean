import K23UniformAlgebra
import K23EnvelopeCost
import K23GeneralEnergy

namespace K23.UniformEndpoint
open Trace Wedge
open EightEndpoint (pack envelopeU envelopeV envelopeW envelopeH squares realized_single)
open BinarySplits (V Colouring)
open GeneralCycles (count costs)
variable {t : Nat}

private theorem monotone (g h : Colour → Int) (p : ∀ i, g i ≤ h i) :
    total palette g ≤ total palette h := by
  unfold total palette
  induction List.finRange 6 with
  | nil => exact Int.le_refl _
  | cons i l ih => exact Int.add_le_add (p i) ih

private theorem dotSquare (f : Colouring t) (x y : V t) (w : Six.Row) :
    2*(t:Int)*Six.D*charge f x y (dotMatrix w) ≤
      Six.D*Six.D*norm (Trace.comparison f x y) + ((t:Int)*t)*squares w := by
  let T : Int := t
  have h (i j : Colour) :
      (2*T*Six.D)*((comparison f x y i j : Int)*dotMatrix w i j) ≤
      (Six.D*Six.D)*(Trace.comparison f x y i j*Trace.comparison f x y i j) +
        (T*T)*(dotMatrix w i j*dotMatrix w i j) := by
    rw [DegreeSix.sameEntries]
    let m : Int := comparison f x y i j
    let z := dotMatrix w i j
    let q := Six.D*m-T*z
    have nn : 0 ≤ q*q := by
      rcases Int.le_total 0 q with a|a
      · exact Int.mul_nonneg a a
      · have hh := Int.mul_nonneg (Int.neg_nonneg_of_nonpos a) (Int.neg_nonneg_of_nonpos a)
        simpa only [Int.neg_mul_neg] using hh
    change (2*T*Six.D)*(m*z) ≤ (Six.D*Six.D)*(m*m)+(T*T)*(z*z)
    dsimp only [q] at nn
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at nn
    rw [show Six.D*m*(Six.D*m) = (Six.D*Six.D)*(m*m) by ac_rfl,
      show Six.D*m*(T*z) = (Six.D*T)*(m*z) by ac_rfl,
      show T*z*(Six.D*m) = (Six.D*T)*(m*z) by ac_rfl,
      show T*z*(T*z) = (T*T)*(z*z) by ac_rfl] at nn
    rw [show 2*T*Six.D*(m*z) = 2*((Six.D*T)*(m*z)) by ac_rfl]
    omega
  unfold charge norm squares
  simp only [pairs,Trace.lmul,←Trace.add]
  exact monotone _ _ fun i => monotone _ _ fun j => h i j

set_option maxHeartbeats 800000 in
theorem envelope {f : Colouring t} (hf : Balanced (6*t+1) t f) {x y z : V t}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {d : Triangle.Branch} (rd : realized f x y z d) (ok : check d)
    {j p lam : Int} (ln : 0 ≤ lam)
    (a : (count f x y : Int) ≤ j) (b : (count f x z : Int) ≤ j)
    (lo : t ≤ 2*count f y z) (hi : count f y z ≤ 2*t)
    (jh : 4*j ≤ 3*(t:Int))
    (p1 : p ≤ 152500*(t:Int)*t-125000*t*j) (p2 : p ≤ 240000*(t:Int)*t-300000*t*j) :
    p ≤ costs lam f y z := by
  obtain ⟨w,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ rd.2)
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨_,hu,hv,hl,hr,cap,sl⟩,cert⟩,bd⟩ := h
  have H := applyDual f hf xy xz yz (realized_single rd) cert
  unfold envelopeU envelopeV envelopeW Wedge.diag at H
  rw [charge_diag,charge_diag,charge_add,charge_scale,charge_diag] at H
  change _ ≤ w[18]!*(count f x y : Int) + w[19]!*(count f x z : Int) +
    (2*charge f y z (dotMatrix w) + ((3250000:Int)-w[20]!+w[21]!)*(count f y z : Int)) at H
  have au := Int.mul_le_mul_of_nonneg_left a hu
  have bv := Int.mul_le_mul_of_nonneg_left b hv
  obtain ⟨dt,dk⟩ := comparison_diag_le f hf yz
  have co := envelope_cost (Trace.comparison f y z) t lam w[20]! w[21]! (f y z)
    (by omega) ln hl cap hr (by rw [trace_agreement]; omega)
    (by rw [trace_agreement]; unfold count at hi; omega) dt dk
  rw [trace_agreement] at co
  rw [GeneralCycles.cost_eq lam yz lo]
  have pr := interpolate (intercept w) (slope w) t j p (by omega) (by omega) jh
    bd.1 bd.2.1 bd.2.2 p1 p2
  refine combine t j (count f y z) _ (Triangle.mass (pack w)) w[20]! w[21]! w[18]! w[19]!
    _ _ _ _ (by omega) ?_ (dotSquare f y z w) co pr
  omega

end K23.UniformEndpoint
