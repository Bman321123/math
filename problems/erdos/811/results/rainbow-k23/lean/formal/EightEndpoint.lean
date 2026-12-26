import EightBias
import EightPrices

namespace K23.DegreeEight
open Wedge EightEndpoint

private theorem choose_level : ∀ a b : Fin 7, ∀ p q : Bool, a ≠ 0 → b ≠ 0 →
    (∃ jp ∈ targets, (a.val:Int) ≤ jp.1 ∧ (b.val:Int) ≤ jp.1 ∧
      10 * min (if 2 ≤ a.val ∧ a.val ≤ 4 ∧ p then 11648000 else basePrice a.val)
               (if 2 ≤ b.val ∧ b.val ≤ 4 ∧ q then 11648000 else basePrice b.val) ≤ 64*jp.2) ∨
    (a.val ≤ 4 ∧ b.val ≤ 4 ∧ (p ∨ q) ∧
      10 * min (if 2 ≤ a.val ∧ a.val ≤ 4 ∧ p then 11648000 else basePrice a.val)
               (if 2 ≤ b.val ∧ b.val ≤ 4 ∧ q then 11648000 else basePrice b.val) ≤ 64*1820000) := by
  native_decide

theorem certified_endpoint {f : Coloring} {x y z : V} {d : Triangle.Branch}
    (hf : Balanced 49 8 f) (avoid : ¬Rainbow f) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : count f x y ≤ 6) (b : count f x z ≤ 6)
    (lo : 6 ≤ count f y z) (hi : count f y z ≤ 11)
    (rd : realized f x y z d) (ok : check d) :
    min (prices f x y) (prices f x z) ≤ costs f y z := by
  have tri (h : count f y z < 8) : 18 ≤ count f x y + count f x z + count f y z :=
    Triangle.low_triangle f hf (by decide) avoid x y z xy xz yz
      (by change count f x y < 8; omega) (by change count f x z < 8; omega) h
  have e := choose_level ⟨count f x y,by omega⟩ ⟨count f x z,by omega⟩
    (quiet (comparison f x y) (count f x y) 1) (quiet (comparison f x z) (count f x z) 1)
    (fun h => Nat.ne_of_gt (count_pos f x y) (congrArg Fin.val h))
    (fun h => Nat.ne_of_gt (count_pos f x z) (congrArg Fin.val h))
  obtain ⟨tests,raised⟩ := Bool.and_eq_true_iff.mp ok
  rcases e with ⟨⟨j,target⟩,jt,ja,jb,bound⟩|⟨ja,jb,pq,bound⟩
  · have lev := List.all_eq_true.mp tests (j,target) jt
    have jl : j ≤ 6 := by simp [targets] at jt; rcases jt with h|h|h|h|h|h <;> omega
    have hn : 64*target ≤ 10 * costs f y z := by
      rcases Bool.or_eq_true_iff.mp lev with he|hr
      · exact envelope_endpoint hf xy xz yz rd he ja jb lo hi
      · exact raw_endpoint hf xy xz yz rd hr jl ja jb lo hi tri
    change 10 * min (prices f x y) (prices f x z) ≤ 64*target at bound
    omega
  · rcases Bool.or_eq_true_iff.mp raised with h|h
    · have hn := raw_endpoint hf xy xz yz rd h (by decide)
        (show (count f x y : Int) ≤ 4 by exact Int.ofNat_le.mpr ja)
        (show (count f x z : Int) ≤ 4 by exact Int.ofNat_le.mpr jb) lo hi tri
      change 10 * min (prices f x y) (prices f x z) ≤ 64*1820000 at bound
      omega
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      rcases pq with p|q
      · exact False.elim (bias_excludes hf xy xz yz rd l ja jb (show CanRaise f x y from by unfold CanRaise; exact of_decide_eq_true p))
      · exact False.elim (bias_excludes hf xy xz yz rd r ja jb (show CanRaise f x z from by unfold CanRaise; exact of_decide_eq_true q))

set_option maxHeartbeats 1000000 in
theorem endpoints {f : Coloring} (hf : Balanced 49 8 f) (avoid : ¬ Rainbow f)
    (nn : ∀ x y, 0 ≤ costs f x y) (x y z : V) (yz : y ≠ z) (xy : x ≠ y) (xz : x ≠ z) :
    min (prices f x y) (prices f x z) ≤ costs f y z := by
  by_cases a : count f x y ≤ 6
  · by_cases b : count f x z ≤ 6
    · have lo : 6 ≤ count f y z := by
        by_cases h : count f y z < 8
        · have tri : 18 ≤ count f x y + count f x z + count f y z :=
            Triangle.low_triangle f hf (by decide) avoid x y z xy xz yz
              (by change count f x y < 8; omega) (by change count f x z < 8; omega) h
          omega
        · omega
      by_cases hi : count f y z ≤ 11
      · obtain ⟨s,hs,ts⟩ := Triangle.oriented f hf avoid xy (show Triangle.agreement f x y < 8 from by
          change count f x y < 8; omega)
        obtain ⟨r,hr,tr⟩ := Triangle.oriented f hf avoid xz (show Triangle.agreement f x z < 8 from by
          change count f x z < 8; omega)
        by_cases e : s = r
        · subst r
          have com : 25 ≤ count f y x + count f y z + count f x z :=
            Triangle.common f hf avoid xy.symm yz xz hs (fun u yu xu => (ts u xu yu).symm)
              (fun u zu xu => (tr u xu zu).symm)
          rw [count_sym hf y x] at com
          omega
        obtain ⟨p,ip,sp,hp,hq⟩ := normalize hs hr e
        let g := recolour f p
        have hg := balanced f p hf ip sp
        have ga := avoids f p avoid ip
        obtain ⟨d,hd,rd⟩ := cover g hg ga xy xz yz (twins f p ts hp) (twins f p tr hq)
        obtain ⟨q,sw,e',iq,sq,he,hcheck⟩ := EightEndpoint.certified_orbit hg hd rd
        let k := recolour g q
        have hk := balanced g q hg iq sq
        have ka := avoids g q ga iq
        have kc (u v) : count k u v = count f u v :=
          (counts g q iq u v).trans (counts f p ip u v)
        have kp (u v) : prices k u v = prices f u v :=
          (prices_recolour g q iq sq u v).trans (prices_recolour f p ip sp u v)
        have kt (u v) : costs k u v = costs f u v :=
          (costs_recolour g q iq sq u v).trans (costs_recolour f p ip sp u v)
        have a' : count k x y ≤ 6 := kc x y ▸ a
        have b' : count k x z ≤ 6 := kc x z ▸ b
        have lo' : 6 ≤ count k y z := kc y z ▸ lo
        have hi' : count k y z ≤ 11 := kc y z ▸ hi
        cases sw
        · have h := certified_endpoint hk ka xy xz yz a' b' lo' hi' he hcheck
          change min (prices k x y) (prices k x z) ≤ costs k y z at h
          simpa only [kp,kt] using h
        · have l : 6 ≤ count k z y := count_sym hk y z ▸ lo'
          have u : count k z y ≤ 11 := count_sym hk y z ▸ hi'
          have h := certified_endpoint hk ka xz xy yz.symm b' a' l u he hcheck
          change min (prices k x z) (prices k x y) ≤ costs k z y at h
          rw [kp,kp,kt,Int.min_comm,costs_sym hf z y] at h
          exact h
      · have E := (energy_bounds hf avoid yz).2 (by omega)
        have p := (price_bounds (comparison f x y) (count f x y)).2
        unfold costs
        rw [if_pos ⟨yz,lo⟩]
        exact Int.le_trans (Int.min_le_left ..) (by unfold prices; omega)
    · have h : prices f x z = 0 := price_zero _ _ (by omega)
      rw [h]
      exact Int.le_trans (Int.min_le_right ..) (nn y z)
  · have h : prices f x y = 0 := price_zero _ _ (by omega)
    rw [h]
    exact Int.le_trans (Int.min_le_left ..) (nn y z)

end K23.DegreeEight
