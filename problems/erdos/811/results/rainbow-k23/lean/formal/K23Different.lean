import K23Common
import K23Estimates

namespace K23.DegreeSix

def Different (f : Coloring) : Prop :=
  ∀ x y z, x ≠ z → x ≠ y → z ≠ y → count f x y ≤ 5 → count f z y ≤ 5 →
    4 ≤ count f x z → count f x z ≤ 9 →
    ∀ s ∈ Triangle.sides, ∀ r ∈ Triangle.sides, s ≠ r →
    Cut.Twins f s x y → Cut.Twins f r z y →
    min (prices f x y) (prices f z y) ≤ costs f x z

theorem endpoint_of_different {f : Coloring} (hf : Balanced 37 6 f) (avoid : ¬Rainbow f)
    (diff : Different f) : Endpoint f := by
  intro x y z xz xy zy a b c
  obtain ⟨s,hs,tx⟩ := Triangle.oriented f hf avoid xy (Nat.lt_succ_of_le a)
  obtain ⟨r,hr,tz⟩ := Triangle.oriented f hf avoid zy (Nat.lt_succ_of_le b)
  have rev : Triangle.agreement f y z = count f z y := count_sym f hf y z
  have lo : 4 ≤ count f x z := by
    by_cases h : count f x z < 6
    · have d := Triangle.low_triangle f hf (by decide) avoid x y z xy xz zy.symm
        (Nat.lt_succ_of_le a) h (rev.symm ▸ Nat.lt_succ_of_le b)
      rw [rev] at d
      change 14 ≤ count f x y + count f x z + count f z y at d
      omega
    · omega
  by_cases e : s = r
  · subst r
    have d := Triangle.common f hf avoid xy xz zy.symm hs tx tz
    rw [rev] at d
    change 19 ≤ count f x y + count f x z + count f z y at d
    have h := (energy_bounds hf avoid xz).2.1 (by omega)
    apply Int.le_trans (Int.min_le_left ..)
    have eq : prices f x y = 1620000 := by
      unfold prices
      rw [show count f x y = 5 by omega]
      rfl
    rw [eq,costs,if_pos ⟨xz,lo⟩]
    omega
  · exact diff x y z xz xy zy a b lo c s hs r hr e tx tz

end K23.DegreeSix
