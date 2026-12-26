import TenEnvelope
import TenPrices

namespace K23.DegreeTen
open Wedge TenEndpoint

private theorem choose_level : ∀ a b : Fin 9, a ≠ 0 → b ≠ 0 →
    ∃ jp ∈ targets, (a.val:Int) ≤ jp.1 ∧ (b.val:Int) ≤ jp.1 ∧
      10 * min (basePrice a.val) (basePrice b.val) ≤ 100*jp.2 := by native_decide

theorem certified_endpoint {f : Coloring} {x y z : V} {d : Triangle.Branch}
    (hf : Balanced 61 10 f) (avoid : ¬Rainbow f) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : count f x y ≤ 8) (b : count f x z ≤ 8)
    (lo : 6 ≤ count f y z) (hi : count f y z ≤ 14)
    (rd : realized f x y z d) (ok : check d) :
    min (prices f x y) (prices f x z) ≤ costs f y z := by
  obtain ⟨⟨j,target⟩,jt,ja,jb,bound⟩ := choose_level ⟨count f x y,by omega⟩ ⟨count f x z,by omega⟩
    (fun h => Nat.ne_of_gt (count_pos f x y) (congrArg Fin.val h))
    (fun h => Nat.ne_of_gt (count_pos f x z) (congrArg Fin.val h))
  change (count f x y : Int) ≤ j at ja
  change (count f x z : Int) ≤ j at jb
  have tests := List.all_eq_true.mp ok (j,target) jt
  have h : 100*target ≤ 10 * costs f y z := by
    rcases Bool.or_eq_true_iff.mp tests with e|r
    · exact envelope_endpoint hf xy xz yz rd e ja jb lo hi
    · have j5 : j ≤ 5 := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp r).1).2
      have K : 10 ≤ count f y z := by
        by_cases h : count f y z < 10
        · have tri : 22 ≤ count f x y + count f x z + count f y z :=
            Triangle.low_triangle f hf (by decide) avoid x y z xy xz yz
              (by change count f x y < 10; omega) (by change count f x z < 10; omega) h
          omega
        · omega
      exact raw_endpoint hf xy xz yz rd r (by omega) ja jb K hi
  change 10 * min (prices f x y) (prices f x z) ≤ 100*target at bound
  omega

set_option maxHeartbeats 1000000 in
theorem endpoints {f : Coloring} (hf : Balanced 61 10 f) (avoid : ¬ Rainbow f)
    (nn : ∀ x y, 0 ≤ costs f x y) (x y z : V) (yz : y ≠ z) (xy : x ≠ y) (xz : x ≠ z) :
    min (prices f x y) (prices f x z) ≤ costs f y z := by
  by_cases a : count f x y ≤ 8
  · by_cases b : count f x z ≤ 8
    · have lo : 6 ≤ count f y z := by
        by_cases h : count f y z < 10
        · have tri : 22 ≤ count f x y + count f x z + count f y z :=
            Triangle.low_triangle f hf (by decide) avoid x y z xy xz yz
              (by change count f x y < 10; omega) (by change count f x z < 10; omega) h
          omega
        · omega
      by_cases hi : count f y z ≤ 14
      · obtain ⟨s,hs,ts⟩ := Triangle.oriented f hf avoid xy (show Triangle.agreement f x y < 10 from by
          change count f x y < 10; omega)
        obtain ⟨r,hr,tr⟩ := Triangle.oriented f hf avoid xz (show Triangle.agreement f x z < 10 from by
          change count f x z < 10; omega)
        by_cases e : s = r
        · subst r
          have com : 31 ≤ count f y x + count f y z + count f x z :=
            Triangle.common f hf avoid xy.symm yz xz hs (fun u yu xu => (ts u xu yu).symm)
              (fun u zu xu => (tr u xu zu).symm)
          rw [count_sym hf y x] at com
          omega
        obtain ⟨p,ip,sp,hp,hq⟩ := normalize hs hr e
        let g := recolour f p
        have hg := balanced f p hf ip sp
        have ga := avoids f p avoid ip
        obtain ⟨d,hd,rd⟩ := cover g hg ga xy xz yz (twins f p ts hp) (twins f p tr hq)
        obtain ⟨q,sw,e',iq,sq,he,hcheck⟩ := TenEndpoint.certified_orbit hg hd rd
        let k := recolour g q
        have hk := balanced g q hg iq sq
        have ka := avoids g q ga iq
        have kc (u v) : count k u v = count f u v :=
          (counts g q iq u v).trans (counts f p ip u v)
        have kp (u v) : prices k u v = prices f u v :=
          (prices_recolour g q iq u v).trans (prices_recolour f p ip u v)
        have kt (u v) : costs k u v = costs f u v :=
          (costs_recolour g q iq sq u v).trans (costs_recolour f p ip sp u v)
        have a' : count k x y ≤ 8 := kc x y ▸ a
        have b' : count k x z ≤ 8 := kc x z ▸ b
        have lo' : 6 ≤ count k y z := kc y z ▸ lo
        have hi' : count k y z ≤ 14 := kc y z ▸ hi
        cases sw
        · have h := certified_endpoint hk ka xy xz yz a' b' lo' hi' he hcheck
          change min (prices k x y) (prices k x z) ≤ costs k y z at h
          simpa only [kp,kt] using h
        · have l : 6 ≤ count k z y := count_sym hk y z ▸ lo'
          have u : count k z y ≤ 14 := count_sym hk y z ▸ hi'
          have h := certified_endpoint hk ka xz xy yz.symm b' a' l u he hcheck
          change min (prices k x z) (prices k x y) ≤ costs k z y at h
          rw [kp,kp,kt,Int.min_comm,costs_sym hf z y] at h
          exact h
      · have E := (energy_bounds hf avoid yz).2 (by omega)
        have p := (price_bounds (count f x y)).2
        unfold costs
        rw [if_pos ⟨yz,lo⟩]
        exact Int.le_trans (Int.min_le_left ..) (by unfold prices; omega)
    · have h : prices f x z = 0 := price_zero _ (by omega)
      rw [h]
      exact Int.le_trans (Int.min_le_right ..) (nn y z)
  · have h : prices f x y = 0 := price_zero _ (by omega)
    rw [h]
    exact Int.le_trans (Int.min_le_left ..) (nn y z)

end K23.DegreeTen
