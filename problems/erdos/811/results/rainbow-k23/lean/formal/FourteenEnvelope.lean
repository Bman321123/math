import FourteenNorm
import FourteenEndpointData

namespace K23.DegreeFourteen
open Trace Wedge
open EightEndpoint (pack envelopeU envelopeV envelopeW envelopeH squares realized_single)
open FourteenEndpoint

private theorem dotSquare (f : Coloring) (x y : V) (w : Six.Row) :
    28*Six.D*charge f x y (dotMatrix w) ≤
      Six.D*Six.D*norm (Trace.comparison f x y) + 196*squares w := by
  have h (i j : Colour) :
      (28*Six.D)*((comparison f x y i j : Int)*dotMatrix w i j) ≤
      (Six.D*Six.D)*(Trace.comparison f x y i j*Trace.comparison f x y i j) +
        196*(dotMatrix w i j*dotMatrix w i j) := by
    rw [DegreeSix.sameEntries]
    let m : Int := comparison f x y i j
    let z := dotMatrix w i j
    let q := Six.D*m-14*z
    have nn : 0 ≤ q*q := by
      rcases Int.le_total 0 q with h|h
      · exact Int.mul_nonneg h h
      · have hh := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
        simpa only [Int.neg_mul_neg] using hh
    change (28*Six.D)*(m*z) ≤ (Six.D*Six.D)*(m*m)+196*(z*z)
    dsimp only [q] at nn
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at nn
    rw [show Six.D*m*(Six.D*m) = (Six.D*Six.D)*(m*m) by ac_rfl,
      show Six.D*m*(14*z) = (Six.D*14)*(m*z) by ac_rfl,
      show 14*z*(Six.D*m) = (Six.D*14)*(m*z) by ac_rfl,
      show 14*z*(14*z) = (14*14)*(z*z) by ac_rfl] at nn
    unfold Six.D at nn ⊢
    omega
  unfold charge norm squares
  simp only [pairs,Trace.lmul,←Trace.add]
  exact monotone _ _ fun i => monotone _ _ fun j => h i j

private theorem diag_bounds {f : Coloring} (hf : Balanced 85 14 f) {x y : V} (xy : x ≠ y) :
    Trace.comparison f x y (f x y) (f x y) ≤ 14 ∧
    Trace.comparison f x y (f x y) (f x y) ≤ (count f x y : Int) := by
  let c := f x y
  have get (g : Colour → Nat) (s : List Colour) (mem : c ∈ s) :
      g c ≤ (s.map g).sum := by
    induction s with
    | nil => simp at mem
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | h
      · omega
      · have := ih h; omega
  have all (i : Colour) : i ∈ Trace.palette := by revert i; decide
  have cm := all c
  have a := get (comparison f x y c) Trace.palette cm
  have b := get (fun i => comparison f x y i i) Trace.palette cm
  change comparison f x y c c ≤ sumSix (comparison f x y c) at a
  change comparison f x y c c ≤ count f x y at b
  rw [comparison_row f x y xy hf c] at a
  simp only [DegreeSix.sameEntries]
  exact ⟨Int.ofNat_le.mpr a,Int.ofNat_le.mpr b⟩

private theorem envelopeCost {f : Coloring} (hf : Balanced 85 14 f) {x y : V} (xy : x ≠ y)
    (lo : 8 ≤ count f x y) (hi : count f x y ≤ 20)
    (l r : Int) (ln : 0 ≤ l) (rn : 0 ≤ r) (cap : 2*l ≤ 5*Six.D) :
    Six.D*Six.D*norm (Trace.comparison f x y) + 14*Six.D*(13*Six.D/4-l+r)*(count f x y : Int) -
      1078*Six.D*Six.D + 196*Six.D*(l-2*r) ≤ (10*Six.D)*costs f x y := by
  have ⟨da,db⟩ := diag_bounds hf xy
  unfold costs energy Trace.comparisonEnergy Trace.gain
  rw [if_pos ⟨xy,show 7 ≤ count f x y by omega⟩]
  dsimp only
  rw [trace_count]
  have h : count f x y = 8 ∨ count f x y = 9 ∨ count f x y = 10 ∨ count f x y = 11 ∨
      count f x y = 12 ∨ count f x y = 13 ∨ count f x y = 14 ∨ count f x y = 15 ∨
      count f x y = 16 ∨ count f x y = 17 ∨ count f x y = 18 ∨ count f x y = 19 ∨ count f x y = 20 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] at db ⊢ <;>
    simp [gain,Six.D,Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_comm] at cap ⊢ <;> omega

theorem envelope_endpoint {f : Coloring} (hf : Balanced 85 14 f) {x y z : V}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {d : Triangle.Branch} (rd : realized f x y z d)
    {j target : Int} (ok : envelope d j target)
    (a : (count f x y : Int) ≤ j) (b : (count f x z : Int) ≤ j)
    (lo : 8 ≤ count f y z) (hi : count f y z ≤ 20) :
    196*target ≤ 10 * costs f y z := by
  obtain ⟨w,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ rd.2)
  simp only [envelopeGood,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,hu,hv,hl,hr,cap⟩,cert⟩,bd⟩ := h
  have H := applyDual f hf xy xz yz (realized_single rd) cert
  unfold envelopeU envelopeV envelopeW Wedge.diag at H
  rw [charge_diag,charge_diag,charge_add,charge_scale,charge_diag] at H
  change _ ≤ w[18]!*(count f x y : Int) + w[19]!*(count f x z : Int) +
    (2*charge f y z (dotMatrix w) + (13*Six.D/4-w[20]!+w[21]!)*(count f y z : Int)) at H
  have au := Int.mul_le_mul_of_nonneg_left a hu
  have bv := Int.mul_le_mul_of_nonneg_left b hv
  have dot := dotSquare f y z w
  have cost := envelopeCost hf yz lo hi w[20]! w[21]! hl hr cap
  simp only [Six.D,Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_comm] at H au bv dot cost bd
  have prod (k p : Int) : k * ((14 : Int) * (1000000 : Int) * p) =
      ((14 : Int) * (1000000 : Int)) * (k*p) := by ac_rfl
  simp only [prod] at cost
  omega

end K23.DegreeFourteen
