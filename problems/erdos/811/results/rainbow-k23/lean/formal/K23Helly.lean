import K23Support

/-! A pair of different directed triangles sharing an arc forces that arc
on every triangle meeting both. The additional test handles equal splits. -/
namespace K23.Helly

abbrev Tri := Colour × Colour × Colour

def valid (t : Tri) : Bool :=
  t.1 != t.2.1 && t.2.1 != t.2.2 && t.2.2 != t.1

def uses (t : Tri) (i : Colour) : Bool :=
  i == t.1 || i == t.2.1 || i == t.2.2

def arc (t : Tri) (i j : Colour) : Bool :=
  (i == t.1 && j == t.2.1) || (i == t.2.1 && j == t.2.2) ||
    (i == t.2.2 && j == t.1)

def meet (t u : Tri) : Prop := ∃ i j, arc t i j ∧ arc u i j

private def hits (t u : Tri) :=
  arc u t.1 t.2.1 || arc u t.2.1 t.2.2 || arc u t.2.2 t.1

private theorem hit {t u : Tri} (h : meet t u) : hits t u := by
  obtain ⟨i,j,hij,h⟩ := h
  simp only [arc,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hij
  simp only [hits,Bool.or_eq_true]
  rcases hij with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩ <;> simp [h]

private def cycles : List Tri :=
  let C := List.finRange 6
  (C.flatMap fun a => C.flatMap fun b => C.map fun c => (a,b,c)).filter valid

private theorem mem {t : Tri} (h : valid t) : t ∈ cycles := by
  obtain ⟨a,b,c⟩ := t
  have member (i : Colour) : i ∈ List.finRange 6 := by revert i; decide
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨a,member a,?_⟩,h⟩
  exact List.mem_flatMap.mpr ⟨b,member b,List.mem_map.mpr ⟨c,member c,rfl⟩⟩

private theorem forced : cycles.all (fun t => cycles.all fun u =>
    !hits t u || decide (∀ i j, arc t i j = arc u i j) ||
      cycles.all fun v => !hits t v || !hits u v ||
        decide (∀ i j, arc t i j → arc u i j → arc v i j)) := by native_decide

private def sameSplit (t u : Tri) : Prop :=
  (∀ i, uses t i = uses u i) ∨ (∀ i, uses t i = !(uses u i))
private instance (t u : Tri) : Decidable (sameSplit t u) := by
  unfold sameSplit
  infer_instance

private theorem oriented : cycles.all (fun t => cycles.all fun u =>
    decide (¬sameSplit t u) || decide (∀ i j, arc t i j = arc u i j) ||
      cycles.all fun v => !hits t v || !hits u v || decide (sameSplit t v)) := by
  native_decide

theorem sameArcs {t u v : Tri} (ht : valid t) (hu : valid u) (hv : valid v)
    (same : (∀ i, uses t i = uses u i) ∨ (∀ i, uses t i = !(uses u i)))
    (diff : ¬ ((∀ i, uses t i = uses v i) ∨ (∀ i, uses t i = !(uses v i))))
    (tv : meet t v) (uv : meet u v) : ∀ i j, arc t i j = arc u i j := by
  have cert := List.all_eq_true.mp (List.all_eq_true.mp oriented t (mem ht)) u (mem hu)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true, Bool.not_eq_true'] at cert
  rcases cert with (bad|eq)|h
  · exact (bad same).elim
  · exact eq
  · have hv' := h v (mem hv)
    simp [hit tv,hit uv] at hv'
    exact (diff hv').elim

theorem arc_ne {t : Tri} {i j : Colour} (ht : valid t) (e : arc t i j) : i ≠ j := by
  simp [valid] at ht
  simp [arc] at e
  rcases e with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩ <;> simp [ht]

theorem helly (A : Tri → Prop) (nonempty : ∃ t, A t) (ok : ∀ t, A t → valid t)
    (pair : ∀ t u, A t → A u → meet t u) :
    ∃ i j, i ≠ j ∧ ∀ t, A t → arc t i j := by
  obtain ⟨t,ht⟩ := nonempty
  by_cases all : ∀ u, A u → ∀ i j, arc t i j = arc u i j
  · obtain ⟨i,j,e,_⟩ := pair t t ht ht
    exact ⟨i,j,arc_ne (ok t ht) e,fun u hu => (all u hu i j).symm.trans e⟩
  · have alt : ∃ u, A u ∧ ¬ ∀ i j, arc t i j = arc u i j := by
      exact Classical.byContradiction fun h => all fun u hu =>
        Classical.byContradiction fun bad => h ⟨u,hu,bad⟩
    obtain ⟨u,hu,diff⟩ := alt
    have cert := List.all_eq_true.mp (List.all_eq_true.mp forced t (mem (ok t ht))) u (mem (ok u hu))
    simp only [hit (pair t u ht hu),Bool.not_true,Bool.false_or,Bool.or_eq_true,
      decide_eq_true_eq,List.all_eq_true] at cert
    obtain ⟨i,j,e,g⟩ := pair t u ht hu
    refine ⟨i,j,arc_ne (ok t ht) e,?_⟩
    intro v hv
    have h := (cert.resolve_left diff) v (mem (ok v hv))
    simp [hit (pair t v ht hv),hit (pair u v hu hv)] at h
    exact h i j e g

end K23.Helly
