import K23FiniteTables

namespace K23.GeneralCycles
open BinarySplits (Colouring V)
open TripleBlocks Wedge
variable {t : Nat} {f : Colouring t} {x y : V t} {c : Config}

theorem upper_recolour (lam : Int) (f : Colouring t) (p : Colour → Colour)
    (ii : inj p) (sur : onto p) (x y : V t) :
    energy lam f x y ≤ valueUpper t lam (comparison (recolour f p) x y) := by
  let M := comparison (recolour f p) x y
  let A : Trace.Matrix := fun i j => ↑(M i j)
  let B := Trace.comparison f x y
  have entries (i j : Colour) : A (p i) (p j) = B i j := by
    unfold A M B
    rw [DegreeSix.sameEntries,comp f p ii]
  have trace : Trace.tr A = Trace.tr B := by
    unfold Trace.tr
    rw [palette_relabel p ii sur (fun i => A i i)]
    simp only [entries]
  have norm : Trace.norm A = Trace.norm B := by
    unfold Trace.norm Trace.pairs
    rw [palette_relabel p ii sur (fun i => Trace.total Trace.palette fun j => A i j * A i j)]
    congr 1
    funext i
    rw [palette_relabel p ii sur (fun j => A (p i) j * A (p i) j)]
    simp only [entries]
  have diag (d : Colour) : A d d ≤ (maxDiag M : Int) := by
    have casesD : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by revert d; decide
    rcases casesD with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold A maxDiag <;> omega
  have h := diag (p (f x y))
  rw [entries] at h
  unfold valueUpper energy Trace.comparisonEnergy Trace.gain
  dsimp only
  change _ ≤ 125000*((t:Int)*t) + 100000*(Trace.tr A * Trace.tr A - Trace.norm A -
    2*(Trace.tr A - maxDiag M)) + (625000*t+lam*t-200000)*((t:Int)-Trace.tr A)
  rw [trace,norm]
  unfold B at h ⊢
  omega

theorem paid_low {w : Nat → Nat} {p : Colour → Colour} {s : Triangle.Mask}
    (xy : x ≠ y) (low : 2*count f x y < t)
    (hs : s ∈ Triangle.sides) (tw : Cut.Twins f s x y)
    (ii : inj p) (sur : onto p) (send : sends p s 7)
    (h : inspect t c (comparison (recolour f p) x y) (count f x y) w) :
    Paid c.lam c.price c.res c.layers f x y w := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨fun q hq => restore xy hs tw ii sur send (h.1 q hq),fun _ => ?_⟩
  rw [costs,if_neg (by omega),Int.add_zero]
  exact Int.le_trans (upper_recolour c.lam f p ii sur x y) h.2

def Above (t : Nat) (c : Config) :=
  ∀ k, 0 < k → t ≤ 2*k → reward t c.lam k ≤ c.price k + c.res k

theorem positive (f : Colouring t) (x y : V t) : 0 < count f x y := by
  unfold count Triangle.agreement
  rw [comparison_trace]
  omega

theorem paid_other (above : Above t c) (h : x ≠ y → t ≤ 2*count f x y) :
    Paid c.lam c.price c.res c.layers f x y (fun _ => 0) := by
  refine ⟨fun _ _ => ⟨by omega,by intro h; omega,by intro h; omega,by intro h; omega⟩,?_⟩
  intro xy
  have z (l : Layers) : pay (fun _ => 0) l = 0 := by
    induction l with
    | nil => rfl
    | cons p l ih => cases p; simp [pay,ih]
  rw [costs,if_pos ⟨xy,h xy⟩,z]
  have := above _ (positive f x y) (h xy)
  omega

theorem paid_both (table : checkTable t c) (above : Above t c)
    (hf : Balanced (6*t+1) t f) (avoid : ¬Rainbow f) (x y : V t) :
    ∃ w, Paid c.lam c.price c.res c.layers f x y w ∧ Paid c.lam c.price c.res c.layers f y x w := by
  by_cases h : x ≠ y ∧ 2*count f x y < t
  · obtain ⟨xy,low⟩ := h
    obtain ⟨s,hs,tw⟩ := Triangle.oriented f hf avoid xy (show count f x y < t by omega)
    obtain ⟨p,ii,sur,send,ou,ov⟩ := Wedge.normalize_ordered f x y hs
    let g := Wedge.recolour f p
    have hg := Wedge.balanced f p hf ii sur
    obtain ⟨u,hu,v,hv,e⟩ := blocks_cover hg xy (Wedge.twins f p tw send)
    have k : sumSix (fun i => comparison g x y i i) = count f x y := Wedge.counts f p ii x y
    have kk := k
    rw [e,block_trace] at kk
    change ordered (comparison g x y) 0 1 2 at ou
    change ordered (comparison g x y) 3 4 5 at ov
    rw [e] at ou ov
    have du : u ∈ lowQuads t := List.mem_filter.mpr ⟨hu, Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (show 2*u.trace < t by omega),decide_eq_true ou⟩⟩
    have dv : v ∈ lowQuads t := List.mem_filter.mpr ⟨hv, Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (show 2*v.trace < t by omega),decide_eq_true ov⟩⟩
    have d := List.all_eq_true.mp (List.all_eq_true.mp table u du) v dv
    simp only [if_pos (show 2*(u.trace+v.trace) < t by omega)] at d
    rw [←e] at d
    change testPair t c (comparison g x y) = true at d
    simp only [testPair,k,if_pos (And.intro (positive f x y) low),Bool.and_eq_true] at d
    refine ⟨readRate (cachedRates t (comparison g x y) (count f x y)),paid_low xy low hs tw ii sur send d.1,?_⟩
    have rev : Cut.Twins f s y x := fun z yz xz => (tw z xz yz).symm
    have swap : (fun i j => comparison g x y j i) = comparison g y x :=
      funext fun i => funext fun j => comparison_swap g x y hg j i
    have r := d.2
    rw [swap] at r
    apply paid_low (Ne.symm xy) (by rw [count_sym hf y x]; exact low) hs rev ii sur send
    rw [count_sym hf y x]
    exact r
  · have far (xy : x ≠ y) : t ≤ 2*count f x y := Nat.le_of_not_gt fun low => h ⟨xy,low⟩
    exact ⟨_,paid_other above far,
      paid_other above (fun yx => (count_sym hf x y) ▸ far (Ne.symm yx))⟩

end K23.GeneralCycles
