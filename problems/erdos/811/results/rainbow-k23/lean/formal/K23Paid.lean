import K23Restore

namespace K23.DegreeSix

def prices (f : Coloring) (x y : V) := fee (comparison f x y) (count f x y)
def costs (f : Coloring) (x y : V) : Int :=
  if x ≠ y ∧ 4 ≤ count f x y then (gain (count f x y) : Int) - Trace.energy f x y else 0

structure Paid (f : Coloring) (x y : V) (a b : Nat) : Prop where
  first : Good f x y 1 a
  second : Good f x y 2 b
  nonneg : 0 ≤ costs f x y
  total : x ≠ y → Trace.energy f x y + costs f x y ≤
    prices f x y + residual f x y + (73080*(a:Int)+75000*(b:Int)) + marks f x y

variable {p : Colour → Colour} {f : Coloring} {x y : V} {s : Triangle.Mask}

theorem value_eq (f : Coloring) (x y : V) :
    value (comparison f x y) (f x y) = Trace.energy f x y := by
  have h : Trace.comparison f x y = fun i j => ↑(comparison f x y i j) :=
    funext fun i => funext fun j => sameEntries f x y i j
  unfold Trace.energy
  rw [h]
  rfl

theorem bonus_eq (xy : x ≠ y) (j : Nat) :
    bonus (comparison f x y) (count f x y) j = markedScore f j x y := by
  by_cases h : count f x y ≤ j
  · simp [bonus,quiet,markedScore,indicator,mark,small,xy,h]
    split <;> decide
  · simp [bonus,markedScore,indicator,mark,small,xy,h]

theorem paid_low {a b : Nat} (xy : x ≠ y) (low : count f x y ≤ 5)
    (hs : s ∈ Triangle.sides) (tw : Cut.Twins f s x y)
    (ii : Wedge.inj p) (sur : Wedge.onto p) (send : Wedge.sends p s 7)
    (h : inspectPair (comparison (Wedge.recolour f p) x y) (count f x y) a b) :
    Paid f x y a b := by
  simp only [inspectPair,Bool.and_eq_true,decide_eq_true_eq] at h
  have m := h.2 (Wedge.recolour f p x y)
  rw [value_eq,Wedge.energy_recolour f p ii sur] at m
  have pay : payment (comparison (Wedge.recolour f p) x y) (count f x y) a b =
      prices f x y + residual f x y + (73080*(a:Int)+75000*(b:Int)) + marks f x y := by
    unfold payment prices residual marks
    rw [if_pos low,←bonus_eq xy 1,←bonus_eq xy 2]
    simp only [bonus,fee,cheap_eq f x y ii sur,quiet_eq f x y ii sur]
  rw [pay] at m
  refine ⟨restore xy hs tw ii sur send h.1.1,restore xy hs tw ii sur send h.1.2,?_,?_⟩
  · simp only [costs,xy,true_and]
    split <;> omega
  · intro _
    unfold costs
    simp only [and_iff_right xy]
    exact m.1

theorem empty_good (f : Coloring) (x y : V) (j : Nat) : Good f x y j 0 :=
  ⟨by decide,by intro h; omega,by intro h; omega,by intro h; omega⟩

theorem paid_other (hf : Balanced 37 6 f) (avoid : ¬ Rainbow f)
    (h : x ≠ y → 6 ≤ count f x y) : Paid f x y 0 0 := by
  have zero (xy : x ≠ y) : costs f x y = -Trace.energy f x y := by
    have k := h xy
    simp [costs,xy,show 4 ≤ count f x y by omega,gain,Nat.sub_eq_zero_of_le k]
  refine ⟨empty_good ..,empty_good ..,?_,?_⟩
  · by_cases xy : x ≠ y
    · rw [zero xy]
      have := energy_ge6 hf avoid xy (h xy)
      omega
    · simp [costs,xy]
  · intro xy
    rw [zero xy]
    have h' : 0 ≤ marks f x y := by
      unfold marks markedScore indicator
      repeat split <;> try omega
    have k := h xy
    have h'' : 0 ≤ prices f x y := by unfold prices fee; repeat split <;> try decide
    unfold residual
    split <;> omega

theorem paid_both (hf : Balanced 37 6 f) (avoid : ¬Rainbow f) (x y : V) :
    ∃ w : Nat × Nat, Paid f x y w.1 w.2 ∧ Paid f y x w.1 w.2 := by
  by_cases h : x ≠ y ∧ count f x y ≤ 5
  · obtain ⟨xy,low⟩ := h
    obtain ⟨s,hs,tw⟩ := Triangle.oriented f hf avoid xy (Nat.lt_succ_of_le low)
    obtain ⟨p,ii,sur,send⟩ := Wedge.normalize_one hs
    let g := Wedge.recolour f p
    have hg := Wedge.balanced f p hf ii sur
    obtain ⟨u,hu,v,hv,e⟩ := blocks_cover hg xy (Wedge.twins f p tw send)
    have d := List.all_eq_true.mp (List.all_eq_true.mp local_table u hu) v hv
    rw [←e] at d
    have k : sumSix (fun i => comparison g x y i i) = count f x y := Wedge.counts f p ii x y
    change testPair (comparison g x y) = true at d
    simp only [testPair,k,if_pos (And.intro (count_pos f x y) low),Bool.and_eq_true] at d
    refine ⟨(rate (comparison g x y) (count f x y) 1,rate (comparison g x y) (count f x y) 2),
      paid_low xy low hs tw ii sur send d.1,?_⟩
    have rev : Cut.Twins f s y x := fun z yz xz => (tw z xz yz).symm
    have swap : (fun i j => comparison g x y j i) = comparison g y x :=
      funext fun i => funext fun j => comparison_swap g x y hg j i
    have r := d.2
    rw [swap] at r
    apply paid_low (Ne.symm xy) (by rw [count_sym f hf y x]; exact low) hs rev ii sur send
    rw [count_sym f hf y x]
    exact r
  · have far (xy : x ≠ y) : 6 ≤ count f x y :=
      Nat.lt_of_not_ge (fun e => h ⟨xy,e⟩)
    exact ⟨(0,0),paid_other hf avoid far,
      paid_other hf avoid (fun yx => (count_sym f hf x y) ▸ far (Ne.symm yx))⟩

end K23.DegreeSix
