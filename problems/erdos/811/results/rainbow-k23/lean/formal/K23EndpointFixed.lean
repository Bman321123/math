import K23EndpointLinear
import K23EndpointCost
namespace K23.DegreeSix
open Wedge

def flags (k : Nat) (a b : Bool) : Int × Int :=
  (k, if k = 2 ∧ a = true then 5 else if k = 3 ∧ b = true then 4 else 6)

def tag (M : Table) (k : Nat) := flags k (cheap M 5) (cheap M 4)
def flaggedPrice (k : Nat) (a b : Bool) : Int :=
  if k = 1 then 7290000 else
  if k = 2 then (if a then 7164000 else 4699980) else
  if k = 3 then (if b then 7164000 else 4099968) else
  if k = 4 then 3299976 else if k = 5 then 1620000 else 0

def coversTag (g t : Int × Int) := decide (t.1 ≤ g.1 ∧ t.2 ≤ g.2)

private theorem tagTest : ∀ k l : Fin 6, ∀ a b a' b' : Bool,
    k ≠ 0 → l ≠ 0 →
    Six.levels.any (fun (p,g) => g.any (fun u => coversTag u (flags k.val a b)) &&
      g.any (fun u => coversTag u (flags l.val a' b')) &&
      10 * min (flaggedPrice k.val a b) (flaggedPrice l.val a' b') ≤ 36*p) = true := by
  native_decide

private theorem tagBounds {f : Coloring} {x y : V} (hf : Balanced 37 6 f) (xy : x ≠ y)
    (i j : Colour) (ij : i ≠ j) :
    (comparison f x y i j : Int) ≤ (tag (comparison f x y) (count f x y)).2 := by
  unfold tag flags
  dsimp only
  split
  · rename_i h
    exact Int.ofNat_le.mpr (of_decide_eq_true h.2 i j ij)
  · split
    · rename_i h
      exact Int.ofNat_le.mpr (of_decide_eq_true h.2 i j ij)
    · have h := raw_bound f x y hf xy i j
      simp [comparison,ij]
      omega

private theorem fixedInfo : (Six.fixed.all fun w =>
    w.size == 118 && decide (0 ≤ w[19]! ∧ 0 ≤ w[20]!)) = true := by native_decide

theorem fixed_endpoint {f : Coloring} (hf : Balanced 37 6 f) {x y z : V}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : count f x y ≤ 5) (b : count f x z ≤ 5)
    (lo : 4 ≤ count f y z) (hi : count f y z ≤ 9)
    (triangle : count f y z < 6 → 14 ≤ count f y z + count f x y + count f x z)
    {d : Six.Case} (rd : Realizes f x y z d) (ok : Six.exceptional d) :
    min (prices f x y) (prices f x z) ≤ costs f y z := by
  let A := tag (comparison f x y) (count f x y)
  let B := tag (comparison f x z) (count f x z)
  let K : Int := count f y z
  have test := tagTest ⟨count f x y,by omega⟩ ⟨count f x z,by omega⟩
    (cheap (comparison f x y) 5) (cheap (comparison f x y) 4)
    (cheap (comparison f x z) 5) (cheap (comparison f x z) 4)
    (fun e => Nat.ne_of_gt (count_pos f x y) (congrArg Fin.val e))
    (fun e => Nat.ne_of_gt (count_pos f x z) (congrArg Fin.val e))
  obtain ⟨⟨target,groups⟩,hm,h⟩ := List.any_eq_true.mp test
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb⟩,hprice⟩ := h
  obtain ⟨GA,hGA,hA⟩ := List.any_eq_true.mp ha
  obtain ⟨GB,hGB,hB⟩ := List.any_eq_true.mp hb
  have hA : A.1 ≤ GA.1 ∧ A.2 ≤ GA.2 := of_decide_eq_true hA
  have hB : B.1 ≤ GB.1 ∧ B.2 ≤ GB.2 := of_decide_eq_true hB
  change 10 * min (prices f x y) (prices f x z) ≤ 36*target at hprice
  simp only [Six.exceptional,Bool.and_eq_true] at ok
  have step := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp ok.2 (target,groups) hm) GA hGA) GB hGB
  have member : K ∈ ([4,5,6,7,8,9] : List Int) := by simp [K]; omega
  have step := List.all_eq_true.mp step K member
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at step
  have nok : ¬ (K < 6 ∧ K + GA.1 + GB.1 < 14) := by
    rintro ⟨h₁,h₂⟩
    have t := triangle (by omega)
    have pa : (count f x y : Int) ≤ GA.1 := hA.1
    have pb : (count f x z : Int) ≤ GB.1 := hB.1
    omega
  rcases step with g|g
  · exact False.elim (nok g)
  obtain ⟨row,hr,hinside⟩ := List.any_eq_true.mp (List.all_eq_true.mp g _ rd.2)
  obtain ⟨inRows,hbound⟩ := List.mem_filter.mp hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp inRows
  obtain ⟨hw,ho⟩ := List.mem_filter.mp hw
  have v := linear_sound hf xy xz yz rd (List.mem_append_left _ hw) ho hinside
  have h₀ := arc_bound f x y w hw 0 (by decide) GA.2 (fun i j ij => Int.le_trans (tagBounds hf xy i j ij) hA.2)
  have h₁ := arc_bound f x z w hw 1 (by decide) GB.2 (fun i j ij => Int.le_trans (tagBounds hf xz i j ij) hB.2)
  have rowInfo := List.all_eq_true.mp fixedInfo w hw
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at rowInfo
  simp [ell,rowInfo.1,Int.neg_mul] at v
  change w[19]! * A.1 + GA.2 * Six.sum w 58 88 ≥ charge f x y (arcMatrix w 0) at h₀
  change w[20]! * B.1 + GB.2 * Six.sum w 88 118 ≥ charge f x z (arcMatrix w 1) at h₁
  let bound := Six.base w + w[21]! * K - w[19]! * GA.1 - w[20]! * GB.1 -
    Six.sum w 58 88 * GA.2 - Six.sum w 88 118 * GB.2
  have lower : bound ≤ Six.D * rawNorm f y z := by
    have ha := Int.mul_le_mul_of_nonneg_left hA.1 rowInfo.2.1
    have hb := Int.mul_le_mul_of_nonneg_left hB.1 rowInfo.2.2
    unfold bound K
    simp only [Int.mul_comm (Six.sum w 58 88),Int.mul_comm (Six.sum w 88 118)]
    omega
  have rounded := round_odd (rawNorm_odd f y z hf yz) lower
  have hcost := costs_eq_scaled yz lo hi
  have p : (1-2*((Six.D-bound)/(2*Six.D))) * Six.D + endpointOffset K ≥ 36*target := by
    exact of_decide_eq_true hbound
  change 10 * costs f y z = Six.D * rawNorm f y z + endpointOffset K at hcost
  unfold Six.D at rounded p hcost
  omega
end K23.DegreeSix
