import K23Relabel

/-! Order the two triples independently before checking any local score.
The comparison table need not be symmetric. Ties in the last two
diagonal entries are broken using the first row. -/
namespace K23.Wedge
abbrev Triple := Colour × Colour × Colour
abbrev Counts := Colour → Colour → Nat

def orders (a b c : Colour) : List Triple :=
  [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]

def ordered (M : Counts) (a b c : Colour) : Prop :=
  M a a ≤ M b b ∧ M b b ≤ M c c ∧ (M b b = M c c → M a b ≤ M a c)

instance (M : Counts) (a b c : Colour) : Decidable (ordered M a b c) := by
  unfold ordered
  infer_instance

private theorem sort (M : Counts) (a b c : Colour) :
    ∃ u ∈ orders a b c, ordered M u.1 u.2.1 u.2.2 := by
  simp only [orders,List.mem_cons,List.not_mem_nil,or_false,ordered]
  simp only [exists_eq_or_imp,exists_eq_left]
  omega

private def label (u v : Triple) (i : Colour) : Colour :=
  if i=u.1 then 0 else if i=u.2.1 then 1 else if i=u.2.2 then 2 else
  if i=v.1 then 3 else if i=v.2.1 then 4 else 5

private theorem labels :
    ∀ u ∈ orders 0 1 2, ∀ v ∈ orders 3 4 5,
      let q := label u v
      inj q ∧ onto q ∧ sends q 7 7 ∧
      q u.1=0 ∧ q u.2.1=1 ∧ q u.2.2=2 ∧ q v.1=3 ∧ q v.2.1=4 ∧ q v.2.2=5 := by
  unfold inj onto
  native_decide

theorem normalize_ordered {n : Nat} (f : Fin n → Fin n → Colour) (x y : Fin n)
    {s : Triangle.Mask} (hs : s ∈ Triangle.sides) :
    ∃ p, inj p ∧ onto p ∧ sends p s 7 ∧
      ordered (comparison (recolour f p) x y) 0 1 2 ∧
      ordered (comparison (recolour f p) x y) 3 4 5 := by
  obtain ⟨r,ri,ro,rs⟩ := normalize_one hs
  let g := recolour f r
  obtain ⟨u,hu,ou⟩ := sort (comparison g x y) 0 1 2
  obtain ⟨v,hv,ov⟩ := sort (comparison g x y) 3 4 5
  let q := label u v
  obtain ⟨qi,qo,qs,e0,e1,e2,e3,e4,e5⟩ := labels u hu v hv
  refine ⟨fun i => q (r i),fun i j e => ri i j (qi _ _ e),?_,?_,?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := preimage qo i
    obtain ⟨k,rfl⟩ := preimage ro j
    exact List.any_eq_true.mpr ⟨k,(by decide : ∀ l : Colour, l ∈ Trace.palette) k,by simp [q]⟩
  · apply decide_eq_true
    intro i j h
    exact of_decide_eq_true qs _ _ (of_decide_eq_true rs i j h)
  · change ordered (comparison (recolour g (label u v)) x y) 0 1 2
    rw [←e0,←e1,←e2]
    simpa only [ordered,comp g _ qi] using ou
  · change ordered (comparison (recolour g (label u v)) x y) 3 4 5
    rw [←e3,←e4,←e5]
    simpa only [ordered,comp g _ qi] using ov

end K23.Wedge
