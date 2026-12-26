import TenRestore
import TenSpecialSum

namespace K23.DegreeTen

structure Paid (f : Coloring) (x y : V) (a b c : Nat) : Prop where
  first : Good f x y 2 a
  second : Good f x y 3 b
  third : Good f x y 4 c
  nonneg : 0 ≤ costs f x y
  total : x ≠ y → energy f x y + costs f x y ≤
    prices f x y + residual f x y + cyclePayment a b c + specialPay f x y

variable {p : Colour → Colour} {f : Coloring} {x y : V} {s : Triangle.Mask}

theorem value_eq (f : Coloring) (x y : V) :
    value (comparison f x y) (f x y) = energy f x y := by
  have h : Trace.comparison f x y = fun i j => ↑(comparison f x y i j) :=
    funext fun i => funext fun j => DegreeSix.sameEntries f x y i j
  unfold energy Trace.comparisonEnergy
  rw [h]
  rfl

set_option maxHeartbeats 1000000 in
theorem paid_low {a b c : Nat} (xy : x ≠ y) (low : count f x y ≤ 9)
    (hs : s ∈ Triangle.sides) (tw : Cut.Twins f s x y)
    (ii : Wedge.inj p) (sur : Wedge.onto p) (send : Wedge.sends p s 7)
    (h : inspectPair (comparison (Wedge.recolour f p) x y) (count f x y) a b c) :
    Paid f x y a b c := by
  simp only [inspectPair,Bool.and_eq_true,decide_eq_true_eq] at h
  have m := h.2 (Wedge.recolour f p x y)
  rw [value_eq,energy_recolour f p ii sur] at m
  have tp : tableSpecialPay (comparison (Wedge.recolour f p) x y) (count f x y) ≤
      specialPay f x y := by
    unfold tableSpecialPay
    split
    next h =>
      have v := h
      simp only [tableSpecial,Bool.and_eq_true,decide_eq_true_eq,quiet_recolour f p ii sur x y] at v
      have q : CanRaise f x y := by
        unfold CanRaise
        exact of_decide_eq_true v.1.2
      have lim : LimitedAcross f s x y := by
        intro i j k ne eq neq
        have tt := v.2 (p i) (p j) (p k) (fun e => ne (ii i j e))
          ((sends_equiv sur (by decide) send i j).mp eq)
          (fun e => neq ((sends_equiv sur (by decide) send i k).mpr e))
        simpa only [Wedge.comp f p ii] using tt
      have es : specialEdge f x y := (specialEdge_iff f x y).mpr ⟨⟨xy,v.1.1,q⟩,s,hs,tw,lim⟩
      simp [specialPay,es]
    next _ => unfold specialPay; split <;> decide
  refine ⟨restore xy hs tw ii sur send h.1.1.1,restore xy hs tw ii sur send h.1.1.2,
    restore xy hs tw ii sur send h.1.2,?_,?_⟩
  · simp only [costs,xy,true_and]
    split <;> omega
  · intro _
    unfold costs
    simp only [and_iff_right xy]
    unfold prices residual
    have h := m.1
    omega

theorem empty_good (f : Coloring) (x y : V) (j : Nat) : Good f x y j 0 :=
  ⟨by decide,by intro h; omega,by intro h; omega,by intro h; omega⟩

theorem paid_other (hf : Balanced 61 10 f) (avoid : ¬ Rainbow f)
    (h : x ≠ y → 10 ≤ count f x y) : Paid f x y 0 0 0 := by
  have zero (xy : x ≠ y) : costs f x y = -energy f x y := by
    have k := h xy
    simp [costs,xy,show 6 ≤ count f x y by omega,gain,Nat.sub_eq_zero_of_le k]
  refine ⟨empty_good ..,empty_good ..,empty_good ..,?_,?_⟩
  · by_cases xy : x ≠ y
    · rw [zero xy]
      have := (energy_bounds hf avoid xy).1 (h xy)
      omega
    · simp [costs,xy]
  · intro xy
    rw [zero xy]
    have k := h xy
    have p := price_zero (count f x y) (by omega)
    have r : residualCount (count f x y) = 0 := by
      unfold residualCount
      rw [getElem?_neg] <;> first | rfl | (change ¬ count f x y < 10; omega)
    unfold residual prices
    rw [p,r]
    have n : 0 ≤ specialPay f x y := by unfold specialPay; split <;> decide
    simp [cyclePayment] <;> omega

theorem paid_both (local_table : LocalTable) (hf : Balanced 61 10 f) (avoid : ¬Rainbow f) (x y : V) :
    ∃ w : Nat × Nat × Nat, Paid f x y w.1 w.2.1 w.2.2 ∧ Paid f y x w.1 w.2.1 w.2.2 := by
  by_cases h : x ≠ y ∧ count f x y ≤ 9
  · obtain ⟨xy,low⟩ := h
    obtain ⟨s,hs,tw⟩ := Triangle.oriented f hf avoid xy (Nat.lt_succ_of_le low)
    obtain ⟨p,ii,sur,send,ou,ov⟩ := Wedge.normalize_ordered f x y hs
    let g := Wedge.recolour f p
    have hg := Wedge.balanced f p hf ii sur
    obtain ⟨u,hu,v,hv,e⟩ := blocks_cover hg xy (Wedge.twins f p tw send)
    have kk : u.trace + v.trace ≤ 9 := by
      have countEq : count f x y = u.trace+v.trace := by
        have ee : count g x y = count f x y := Wedge.counts f p ii x y
        rw [←ee]
        change sumSix (fun i => comparison g x y i i) = _
        rw [e,block_trace]
      omega
    change Wedge.ordered (comparison g x y) 0 1 2 at ou
    change Wedge.ordered (comparison g x y) 3 4 5 at ov
    rw [e] at ou ov
    have du : u ∈ lowQuads := List.mem_filter.mpr ⟨hu,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (show u.trace ≤ 9 by omega),decide_eq_true ou⟩⟩
    have dv : v ∈ lowQuads := List.mem_filter.mpr ⟨hv,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (show v.trace ≤ 9 by omega),decide_eq_true ov⟩⟩
    have d := List.all_eq_true.mp (List.all_eq_true.mp local_table u du) v dv
    rw [←e] at d
    have k : sumSix (fun i => comparison g x y i i) = count f x y := Wedge.counts f p ii x y
    change testPair (comparison g x y) = true at d
    simp only [testPair,k,if_pos (And.intro (count_pos f x y) low),Bool.and_eq_true] at d
    refine ⟨(rate (comparison g x y) (count f x y) 2,rate (comparison g x y) (count f x y) 3,rate (comparison g x y) (count f x y) 4),
      paid_low xy low hs tw ii sur send d.1,?_⟩
    have rev : Cut.Twins f s y x := fun z yz xz => (tw z xz yz).symm
    have swap : (fun i j => comparison g x y j i) = comparison g y x :=
      funext fun i => funext fun j => comparison_swap g x y hg j i
    have r := d.2
    rw [swap] at r
    apply paid_low (Ne.symm xy) (by rw [count_sym hf y x]; exact low) hs rev ii sur send
    rw [count_sym hf y x]
    exact r
  · have far (xy : x ≠ y) : 10 ≤ count f x y :=
      Nat.lt_of_not_ge (fun e => h ⟨xy,e⟩)
    exact ⟨(0,0,0),paid_other hf avoid far,
      paid_other hf avoid (fun yx => (count_sym hf x y) ▸ far (Ne.symm yx))⟩

end K23.DegreeTen
