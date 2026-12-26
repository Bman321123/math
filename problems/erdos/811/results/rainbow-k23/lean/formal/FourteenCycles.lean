import FourteenCap
import FourteenArcSum
import FourteenCycleSum
import K23Helly

namespace K23.DegreeFourteen
open Helly

abbrev Rates := V → V → Nat
def active (f : Coloring) (j : Nat) (x y : V) (a b : Colour) :=
  14 + comparison f x y b a ≤ count f x y + j + comparison f x y a b

def aligned (s : Triangle.Mask) (t : Tri) :=
  (∀ i, uses t i = Cut.side s i) ∨ (∀ i, uses t i = !(Cut.side s i))

structure LocalCycles (f : Coloring) (j : Nat) (W : Rates) : Prop where
  sym : ∀ x y, W x y = W y x
  bound : ∀ x y, W x y ≤ 392
  edge : ∀ x y, 0 < W x y → small f j x y
  large : ∀ x y, 196 < W x y → mark f j x y
  shape : ∀ x y, 0 < W x y → (∃ i l, active f j x y i l) →
    ∃ t, valid t ∧ (∃ s ∈ Triangle.sides, Cut.Twins f s x y ∧ aligned s t) ∧
      (∀ i l, active f j x y i l → arc t i l) ∧
      (∀ i l, arc t i l → W x y ≤ 18 * comparison f x y i l)

variable {f : Coloring} {j : Nat} {W : Rates}

private theorem mixed (hf : Balanced 85 14 f) (avoid : ¬ Rainbow f)
    {x : V} (big : 18 < Paths.degree TwinsFourteen.vertices (Paths.positiveEdges W) x)
    {s} (hs : s ∈ Triangle.sides) :
    ∃ z, 0 < W x z ∧ ¬ Cut.Twins f s x z := by
  apply Classical.byContradiction
  intro h
  apply Nat.not_le_of_gt big
  refine Nat.le_trans ?_ (sizeBound hf avoid hs x)
  unfold Paths.degree
  apply Paths.mono
  intro z _
  by_cases e : 0 < W x z
  · have tw : Cut.Twins f s x z := Classical.byContradiction fun g => h ⟨z,e,g⟩
    have a : TwinsFourteen.twin (WedgeFourteen.binary f s) x z := by
      apply TwinsFourteen.twin_iff.mpr
      intro u xu zu
      simp [WedgeFourteen.binary,xu,zu,tw u xu zu]
    simp [a,Paths.positiveEdges,e]
  simp [Paths.positiveEdges,e]

private theorem apart (hf : Balanced 85 14 f) (avoid : ¬Rainbow f)
    (c : LocalCycles f j W) {x y z : V} (hy : 0 < W x y) (hz : 0 < W x z)
    {s} (hs : s ∈ Triangle.sides) (tw : Cut.Twins f s x y) (nt : ¬ Cut.Twins f s x z)
    (hj : j ≤ 6) : ∃ i l, active f j x y i l ∧ active f j x z i l := by
  obtain ⟨xy,ky⟩ := of_decide_eq_true (c.edge x y hy)
  obtain ⟨xz,kz⟩ := of_decide_eq_true (c.edge x z hz)
  have yz : y ≠ z := fun e => nt (e ▸ tw)
  obtain ⟨r,hr,tz⟩ := Triangle.oriented f hf avoid xz (Nat.lt_of_le_of_lt kz (by omega))
  have sr : s ≠ r := fun e => nt (e.symm ▸ tz)
  obtain ⟨i,l,_,a,b⟩ := Wedge.shared f hf avoid xy xz yz hs hr sr tw tz
  unfold Wedge.arc Triangle.agreement at a b
  unfold count Triangle.agreement at ky kz
  exact ⟨i,l,by unfold active count Triangle.agreement; omega,by unfold active count Triangle.agreement; omega⟩

private theorem side_eq {s r : Triangle.Mask} {t u : Tri}
    (a : aligned s t) (b : aligned r u) :
    Cut.SamePartition s r ↔
      ((∀ i, uses t i = uses u i) ∨ (∀ i, uses t i = !(uses u i))) := by
  constructor
  · intro h
    have he (i l : Colour) : uses t i = uses t l ↔ uses u i = uses u l := by
      rcases a with a|a <;> rcases b with b|b <;> simp [a,b,h i l]
    by_cases e : uses t 0 = uses u 0
    · left; intro i
      have := he 0 i
      revert this e
      cases uses t 0 <;> cases uses u 0 <;> cases uses t i <;> cases uses u i <;> decide
    · right; intro i
      have := he 0 i
      revert this e
      cases uses t 0 <;> cases uses u 0 <;> cases uses t i <;> cases uses u i <;> decide
  · intro h i l
    have : uses t i = uses t l ↔ uses u i = uses u l := by
      rcases h with h|h <;> simp [h]
    rcases a with a|a <;> rcases b with b|b <;> simpa [a,b] using this

private theorem withSide {x z : V} {s r : Triangle.Mask} (a : Cut.Twins f r x z)
    (h : Cut.SamePartition s r) : Cut.Twins f s x z :=
  fun u xu zu => (h _ _).mpr (a u xu zu)

def showsArc (f : Coloring) (j : Nat) (W : Rates) (x y : V) (t : Tri) :=
  valid t ∧ (∃ s ∈ Triangle.sides, Cut.Twins f s x y ∧ aligned s t) ∧
    (∀ i l, active f j x y i l → arc t i l) ∧
    (∀ i l, arc t i l → W x y ≤ 18 * comparison f x y i l)

private theorem largeRow (hf : Balanced 85 14 f) (avoid : ¬Rainbow f)
    (c : LocalCycles f j W) (hj : j ≤ 6) (x : V)
    (big : 18 < Paths.degree TwinsFourteen.vertices (Paths.positiveEdges W) x) :
    Paths.total TwinsFourteen.vertices (W x) ≤ 3528 := by
  have existsTri (y) (hy : 0 < W x y) : ∃ t, showsArc f j W x y t := by
    obtain ⟨xy,k⟩ := of_decide_eq_true (c.edge x y hy)
    obtain ⟨s,hs,tw⟩ := Triangle.oriented f hf avoid xy (Nat.lt_of_le_of_lt k (by omega))
    obtain ⟨z,hz,nt⟩ := mixed hf avoid big hs
    obtain ⟨i,l,a,_⟩ := apart hf avoid c hy hz hs tw nt hj
    exact c.shape x y hy ⟨i,l,a⟩
  let A := fun t => ∃ y, 0 < W x y ∧ showsArc f j W x y t
  have pop : ∃ t, A t := by
    apply Classical.byContradiction
    intro empty
    have no (y) : ¬0 < W x y := fun h =>
      let ⟨t,ht⟩ := existsTri y h
      empty ⟨t,y,h,ht⟩
    have z : Paths.degree TwinsFourteen.vertices (Paths.positiveEdges W) x ≤
        Paths.total TwinsFourteen.vertices (fun _ => 0) := by
      apply Paths.mono
      intro y _
      simp [Paths.positiveEdges,no]
    have zero : Paths.total TwinsFourteen.vertices (fun _ => 0) = 0 := by decide
    omega
  have pair (t u) (ht : A t) (hu : A u) : meet t u := by
    obtain ⟨y,hy,vt,⟨s,hs,tw,at'⟩,ta,_⟩ := ht
    obtain ⟨z,hz,vu,⟨r,hr,tz,au⟩,ua,_⟩ := hu
    by_cases same : Cut.Twins f s x z
    · obtain ⟨xz,k⟩ := of_decide_eq_true (c.edge x z hz)
      have cardS {s} (h : s ∈ Triangle.sides) : Cut.card (Cut.side s) = 3 :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).1
      have eq := Cut.unique f hf xz (Nat.lt_of_le_of_lt k (by omega)) (cardS hs) (cardS hr) same tz
      obtain ⟨v,hv,nt⟩ := mixed hf avoid big hs
      obtain ⟨w,vw,⟨p,hp,tv,aw⟩,wa,_⟩ := existsTri v hv
      have diff : ¬ Cut.SamePartition s p := fun h => nt (withSide tv h)
      obtain ⟨i,l,aa,bb⟩ := apart hf avoid c hy hv hs tw nt hj
      obtain ⟨a,b,cc,dd⟩ := apart hf avoid c hz hv hs same nt hj
      have orient := sameArcs vt vu vw ((side_eq at' au).mp eq)
        (fun e => diff ((side_eq at' aw).mpr e))
        ⟨i,l,ta i l aa,wa i l bb⟩ ⟨a,b,ua a b cc,wa a b dd⟩
      exact ⟨i,l,ta i l aa,(orient i l) ▸ ta i l aa⟩
    obtain ⟨i,l,a,b⟩ := apart hf avoid c hy hz hs tw same hj
    exact ⟨i,l,ta i l a,ua i l b⟩
  obtain ⟨i,l,ne,all⟩ := helly A pop (by rintro _ ⟨_,_,ok,_⟩; exact ok) pair
  have bound : Paths.total TwinsFourteen.vertices (W x) ≤ Paths.total TwinsFourteen.vertices
      (fun y => 18 * comparison f x y i l) := by
    apply Paths.mono
    intro y _
    by_cases h : 0 < W x y
    · obtain ⟨t,ht⟩ := existsTri y h
      exact ht.2.2.2 i l (all t ⟨y,h,ht⟩)
    omega
  rw [Paths.mul,arcSum f hf x i l ne] at bound
  exact bound

theorem cycleBound (hf : Balanced 85 14 f) (avoid : ¬Rainbow f)
    (c : LocalCycles f j W) (hj : 1 ≤ j) (hj' : j ≤ 6) :
    Paths.total TwinsFourteen.vertices (fun x => Paths.total TwinsFourteen.vertices (W x)) ≤ 85*3528 := by
  apply Paths.cycle_sum_fourteen W c.sym c.bound _ (largeRow hf avoid c hj')
  intro x y h
  have le (u : V) : Paths.degree TwinsFourteen.vertices (Paths.positiveEdges W) u ≤
      Paths.degree TwinsFourteen.vertices (small f j) u := by
    apply Paths.mono
    intro z _
    by_cases hz : 0 < W u z
    · simp [Paths.positiveEdges,hz,c.edge _ _ hz]
    simp [Paths.positiveEdges,hz]
  exact Nat.le_trans (Nat.add_le_add (le x) (le y)) (capProof hf avoid j hj hj' x y (c.large _ _ h))

end K23.DegreeFourteen
