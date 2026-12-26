import K23GeneralSymmetry
import K23UniformEnvelope
import K23Common

namespace K23.GeneralCycles
open Wedge
open BinarySplits (Colouring V)
variable {t : Nat}

def PriceBound (t : Nat) (lam : Int) (k : Nat) (p : Int) : Prop :=
  0 < p → 4*k ≤ 3*t ∧ p ≤ 5*lam*((t:Int)*t) ∧
    p ≤ 152500*(t:Int)*t-125000*t*k ∧ p ≤ 240000*(t:Int)*t-300000*t*k

set_option maxHeartbeats 1000000 in
theorem endpoints {lam : Int} {price : Nat → Int}
    (ht : 2 ≤ t) (ln : 0 ≤ lam) (lm : lam ≤ 37500)
    (bound : ∀ k, PriceBound t lam k (price k))
    {f : Colouring t} (hf : Balanced (6*t+1) t f) (avoid : ¬Rainbow f)
    (x y z : V t) (yz : y ≠ z) (xy : x ≠ y) (xz : x ≠ z) :
    min (price (count f x y)) (price (count f x z)) ≤ costs lam f y z := by
  let P := min (price (count f x y)) (price (count f x z))
  by_cases pos : 0 < P
  · have pa : P ≤ price (count f x y) := Int.min_le_left ..
    have pb : P ≤ price (count f x z) := Int.min_le_right ..
    obtain ⟨a,cap,_,_⟩ := bound (count f x y) (by omega)
    have b := (bound (count f x z) (by omega)).1
    have ax : count f x y < t := by omega
    have bx : count f x z < t := by omega
    by_cases big : 3*t ≤ 2*count f y z
    · have h := Trace.cost_large (Trace.comparison f y z) t lam (f y z) (by omega) ln lm
        (Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (Trace.comparison_norm f hf avoid yz)))
        (by rw [Trace.trace_agreement]; unfold count at big; omega)
        (tr_cap hf yz) (Trace.comparison_diag_le f hf yz).1
      rw [cost_eq lam yz (by omega)]
      exact Int.le_trans pa (Int.le_trans cap h)
    have lo : t ≤ 2*count f y z := by
      by_cases l : count f y z < t
      · have tri : 2*t+2 ≤ count f x y + count f x z + count f y z :=
          Triangle.low_triangle f hf ht avoid x y z xy xz yz ax bx l
        omega
      omega
    obtain ⟨s,hs,ts⟩ := Triangle.oriented f hf avoid xy ax
    obtain ⟨r,hr,tr⟩ := Triangle.oriented f hf avoid xz bx
    have ne : s ≠ r := by
      rintro rfl
      have com : 3*t+1 ≤ count f y x + count f y z + count f x z :=
        Triangle.common f hf avoid xy.symm yz xz hs (fun u yu xu => (ts u xu yu).symm)
          (fun u zu xu => (tr u xu zu).symm)
      rw [count_sym hf y x] at com
      omega
    obtain ⟨p,ip,sp,hp,hq⟩ := normalize hs hr ne
    let g := recolour f p
    have hg := balanced f p hf ip sp
    obtain ⟨d,hd,rd⟩ := cover g hg (avoids f p avoid ip) xy xz yz (twins f p ts hp) (twins f p tr hq)
    obtain ⟨q,sw,e,iq,sq,he,ok⟩ := certify_on_representatives UniformEndpoint.check
      UniformEndpoint.checked hg hd rd
    let k := recolour g q
    have hk := balanced g q hg iq sq
    have kc (u v) : count k u v = count f u v :=
      (counts g q iq u v).trans (counts f p ip u v)
    have kt (u v) : costs lam k u v = costs lam f u v :=
      (costs_recolour lam g q iq sq u v).trans (costs_recolour lam f p ip sp u v)
    let j := max (count f x y) (count f x z)
    have pj : P ≤ price j := by
      unfold j
      rcases Nat.le_total (count f x y) (count f x z) with l|l
      · rwa [Nat.max_eq_right l]
      rwa [Nat.max_eq_left l]
    obtain ⟨jh,_,p1,p2⟩ := bound j (by omega)
    have l : (count k x y : Int) ≤ j := by rw [kc]; omega
    have u : (count k x z : Int) ≤ j := by rw [kc]; omega
    apply Int.le_trans pj
    rw [← kt]
    cases sw
    · exact UniformEndpoint.envelope hk xy xz yz he ok ln l u (by rw [kc]; omega)
        (by rw [kc]; omega) (by omega) p1 p2
    · rw [costs_sym lam hk y z]
      exact UniformEndpoint.envelope hk xz xy yz.symm he ok ln u l
        (by rw [count_sym hk z y,kc]; omega) (by rw [count_sym hk z y,kc]; omega)
        (by omega) p1 p2
  exact Int.le_trans (Int.le_of_not_gt pos) (nonneg ln hf avoid y z)

end K23.GeneralCycles
