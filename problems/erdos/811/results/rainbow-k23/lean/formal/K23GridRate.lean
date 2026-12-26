import K23GridData

namespace K23.Grid
open GeneralCycles TripleBlocks
variable {t k s r h : Nat}

private theorem single_est (ht : 0 < t) (k h : Nat) :
    min 1600 (30*(80-2*(index t k+1)-h)) * (t*t) ≤ 1600*single t k (h*t/40) := by
  let i := index t k
  let j := h*t/40
  let q := (2*t-2*k-j+1)/2
  let b := 80-2*(i+1)-h
  have lo : 3*t ≤ 2*limit t := by unfold limit; omega
  have hi : b*t ≤ 80*q := by
    have up : 40*k < (i+1)*t := (bucket ht k).2
    have down : j*40 ≤ h*t := Nat.div_mul_le_self _ _
    unfold b
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_assoc]
    unfold q
    omega
  have m := Nat.mul_le_mul hi lo
  have e : b*t*(3*t) = 3*(b*(t*t)) := by ac_rfl
  have e' : 80*q*(2*limit t) = 160*(limit t*q) := by
    rw [show 160 = 80*2 by decide]; ac_rfl
  rw [e,e'] at m
  change min 1600 (30*b) * (t*t) ≤ 1600*min (t*t) (limit t*q)
  suffices a : min 1600 (30*b)*(t*t) ≤ 1600*(t*t) ∧ min 1600 (30*b)*(t*t) ≤ 1600*(limit t*q) by omega
  constructor
  · exact Nat.mul_le_mul_right _ (Nat.min_le_left ..)
  · apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right ..))
    rw [Nat.mul_assoc]
    omega

private theorem inactive (ht : 0 < t) (off : ¬40 ≤ index t k+1+h+index t s) :
    ¬ t ≤ k+h*t/40+s := by
  have a := (bucket ht k).2
  have b := (bucket ht s).2
  have c := Nat.div_mul_le_self (h*t) 40
  have d := Nat.mul_le_mul_right t (show index t k+1+h+(index t s+1) ≤ 40 by omega)
  simp only [Nat.add_mul] at d
  rw [Nat.add_mul] at a b
  omega

theorem rate_est (ht : 0 < t) (k s r h : Nat) :
    rate (index t k) (index t s) (index t r) h * (t*t) ≤
      1600 * layer t k s r (h*t/40) := by
  unfold rate
  split
  · simp
  next l =>
    have u := Nat.mul_le_mul_right t (Nat.le_of_not_gt l)
    have a := (bucket ht k).2
    have kj : k ≤ h*t/40 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have b := single_est ht k h
    have m : single t k (h*t/40) ≤ t*t := Nat.min_le_left ..
    have ds := @inactive t k s h ht
    have dr := @inactive t k r h ht
    unfold layer
    rw [if_neg (Nat.not_lt.mpr kj)]
    simp only [show 1600*(2*(t*t)) = 3200*(t*t) by rw [←Nat.mul_assoc]]
    split <;> split <;> split <;> try split
    all_goals omega

theorem credit_est (ht : 0 < t) (k s r : Nat) :
    credit (index t k) (index t s) (index t r) * sq t ≤
      1600*pay (layer t k s r) (levels t) := by
  have est (h : Nat) : (rate (index t k) (index t s) (index t r) h : Int)*sq t ≤
      1600*(layer t k s r (h*t/40) : Int) := by
    simpa only [sq,Int.natCast_mul] using Int.ofNat_le.mpr (rate_est ht k s r h)
  have := est 6
  have := est 10
  have := est 14
  have := est 16
  have := est 18
  simp only [credit,levels,pay,Int.add_mul,Int.mul_assoc]
  omega

end K23.Grid
