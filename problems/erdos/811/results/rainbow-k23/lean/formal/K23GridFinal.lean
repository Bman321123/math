import K23GridBounds

namespace K23.Grid
open GeneralCycles TripleBlocks
open BinarySplits (Colouring)

private theorem factor (N T L : Int) (tn : 42 ≤ T) (ne : N = 6*T+1) (le : 2*L ≤ 3*T+2) :
    184876*(T*T)*(N*N)+2*(N*(145000*(T*T))+74564*(N*(L*(T*T)))) <
      2*(N*(6*T)*(125000*(T*T)-500000*T)) := by
  have nn : 0 < N := by omega
  have tp : 0 < T := by omega
  have h : 184876*N+2*(145000+74564*L) < 12*(125000*T-500000) := by omega
  have g := Int.mul_lt_mul_of_pos_right h (Int.mul_pos nn (Int.mul_pos tp tp))
  rw [Int.add_mul,Int.mul_assoc 2,Int.add_mul,Int.mul_assoc 12,Int.sub_mul] at g
  rw [Int.mul_sub (N*(6*T))]
  rw [show 184876*N*(N*(T*T)) = 184876*(T*T)*(N*N) by ac_rfl,
    show 145000*(N*(T*T)) = N*(145000*(T*T)) by ac_rfl,
    show 74564*L*(N*(T*T)) = 74564*(N*(L*(T*T))) by ac_rfl] at g
  rw [show (12:Int) = 2*6 by decide,Int.mul_assoc 2,Int.mul_sub 6] at g
  rw [show 6*(125000*T*(N*(T*T))) = N*(6*T)*(125000*(T*T)) by ac_rfl,
    show 6*(500000*(N*(T*T))) = N*(6*T)*(500000*T) by ac_rfl] at g
  exact g

theorem strict {t : Nat} (ht : 42 ≤ t) :
    184876*sq t*(((6*t+1:Nat):Int)*↑(6*t+1:Nat)) +
      2*(((6*t+1:Nat):Int)*↑(145000*(t*t):Nat)+budget t (levels t)) <
    2*(((6*t+1:Nat):Int)*(6*t)*(125000*((t:Int)*t)-500000*t)) := by
  have b : budget t (levels t) = 74564*↑((6*t+1)*(limit t*(t*t)):Nat) := by
    simp only [budget,levels]
    omega
  rw [b]
  simp only [Int.natCast_mul,sq]
  apply factor _ _ (limit t) (by omega) (by omega)
  unfold limit
  omega

theorem large (t : Nat) (ht : 42 ≤ t) (f : Colouring t) (hf : Balanced (6*t+1) t f) :
    Rainbow f := by
  apply Classical.byContradiction
  intro avoid
  have h : 0 < t := by omega
  have lev : ∀ p ∈ levels t, 2*p.1 < t := by
    intro p hp
    simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  have ht2 : 2 ≤ t := by omega
  have weight := low_score_bound hf ht2 avoid (res t) (184876*sq t)
    (Int.mul_nonneg (by decide) (sq_nn t)) (score_cap h) (zero_score h) triangle
  refine close hf ht2 avoid (lam := 29000) (by decide) lev (price_bounds t)
    ?_ weight (scalar_both hf avoid lev (scalar h) (above h)) (strict ht)
  intro x y z xz xy zy
  rw [count_sym hf x y,count_sym hf z y]
  exact endpoints ht2 (by decide) (by decide) (price_bound h) hf avoid y x z xz xy.symm zy.symm

end K23.Grid
