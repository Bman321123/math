import K23EndpointFixed
import K23EndpointNormal
import K23EndpointOrbit

namespace K23.DegreeSix

theorem certified_endpoint : CertifiedEndpoint := by
  intro f x y z d hf avoid xy xz yz a b lo hi rd ok
  have tri (h : count f y z < 6) : 14 ≤ count f x y + count f x z + count f y z :=
    Triangle.low_triangle f hf (by decide) avoid x y z xy xz yz
      (Nat.lt_succ_of_le a) (Nat.lt_succ_of_le b) h
  rw [check_cases] at ok
  rcases Bool.or_eq_true_iff.mp ok with h|h
  · exact normal_sound hf xy xz yz rd h a b lo hi tri
  · exact fixed_endpoint hf xy xz yz a b lo hi (fun hk => by have := tri hk; omega) rd h

theorem degree_six (f : Coloring) (hf : Balanced 37 6 f) : Rainbow f := by
  apply Classical.byContradiction
  intro avoid
  have ep := endpoint_of_different hf avoid (different_of_certified certified_endpoint hf avoid)
  obtain ⟨e⟩ := makeEstimates hf avoid ep
  exact contradiction f hf avoid e

end K23.DegreeSix
