import K23GridScalar

namespace K23.Grid
open GeneralCycles TripleBlocks
variable {t : Nat}

theorem zero_score (ht : 0 < t) (k : Nat) (h : t ≤ k) : res t k = 0 := by
  have i : 40 ≤ index t k := (Nat.le_div_iff_mul_le ht).mpr (by omega)
  unfold res score
  rw [getElem?_neg] <;> first | exact Int.zero_mul _ | (change ¬index t k < 40; omega)

theorem score_cap (ht : 0 < t) (k : Nat) : res t k ≤ 184876*sq t := by
  by_cases l : k < t
  · exact Int.mul_le_mul_of_nonneg_right (bounds ⟨_,idx l⟩).2.2.1 (sq_nn t)
  rw [zero_score ht k (by omega)]
  exact Int.mul_nonneg (by decide) (sq_nn t)

theorem triangle (a b c : Nat) (ha : a < t) (hb : b < t) (hc : c < t)
    (sum : 2*t+2 ≤ a+b+c) : res t a + res t b + res t c ≤ 2*(184876*sq t) := by
  have ht : 0 < t := by omega
  have g : 77 ≤ index t a+index t b+index t c := by
    have x := (bucket ht a).2
    have y := (bucket ht b).2
    have z := (bucket ht c).2
    apply Nat.le_of_mul_le_mul_right _ ht
    simp only [Nat.add_mul,Nat.one_mul] at x y z ⊢
    omega
  have e := triples ⟨_,idx ha⟩ ⟨_,idx hb⟩ ⟨_,idx hc⟩ g
  simpa only [res,Int.add_mul,Int.mul_assoc] using Int.mul_le_mul_of_nonneg_right e (sq_nn t)

theorem price_bounds (t k : Nat) : 0 ≤ price t k ∧ price t k ≤ ↑(145000*(t*t) : Nat) := by
  have b : 0 ≤ fee (index t k) ∧ fee (index t k) ≤ 145000 := by
    by_cases h : index t k < 40
    · exact ⟨(bounds ⟨_,h⟩).1,(bounds ⟨_,h⟩).2.1⟩
    simp [fee,show ¬ index t k < 30 by omega]
  refine ⟨Int.mul_nonneg b.1 (sq_nn t),?_⟩
  simpa only [price,sq,Int.natCast_mul] using Int.mul_le_mul_of_nonneg_right b.2 (sq_nn t)

theorem price_bound (ht : 0 < t) (k : Nat) : PriceBound t 29000 k (price t k) := by
  intro pos
  let i := index t k
  have l : i < 30 := by
    apply Nat.lt_of_not_ge
    intro h
    simp [price,fee,show ¬index t k < 30 by omega] at pos
  have m : 40*k < (i+1)*t := (bucket ht k).2
  have s := Nat.mul_le_mul_right t (show i+1 ≤ 30 by omega)
  refine ⟨by omega,?_,?_,?_⟩
  · simpa only [sq,Int.natCast_mul] using (price_bounds t k).2
  all_goals
    have a : 40*(k:Int) ≤ ((i:Int)+1)*t := by
      simpa only [Int.natCast_mul,Int.natCast_add,Int.natCast_one] using Int.ofNat_le.mpr (Nat.le_of_lt m)
    have b := Int.mul_le_mul_of_nonneg_right a (Int.ofNat_nonneg t)
    rw [show 40*(k:Int)*t = 40*((t:Int)*k) by ac_rfl,Int.mul_assoc] at b
    unfold price fee
    rw [if_pos l]
    let x : Int := 152500-3125*((i:Int)+1)
    let y : Int := 240000-7500*((i:Int)+1)
    have hx := Int.mul_le_mul_of_nonneg_right
      (show min 145000 (min x y) ≤ x from Int.le_trans (Int.min_le_right ..) (Int.min_le_left ..)) (sq_nn t)
    have hy := Int.mul_le_mul_of_nonneg_right
      (show min 145000 (min x y) ≤ y from Int.le_trans (Int.min_le_right ..) (Int.min_le_right ..)) (sq_nn t)
    change min 145000 (min x y) * sq t ≤ _
    have ex : x*sq t = 152500*((t:Int)*t)-3125*(((i:Int)+1)*(t*t : Int)) := by
      unfold x sq; rw [Int.sub_mul,Int.mul_assoc]
    have ey : y*sq t = 240000*((t:Int)*t)-7500*(((i:Int)+1)*(t*t : Int)) := by
      unfold y sq; rw [Int.sub_mul,Int.mul_assoc]
    rw [ex] at hx
    rw [ey] at hy
    simp only [Int.mul_assoc]
    omega

end K23.Grid
