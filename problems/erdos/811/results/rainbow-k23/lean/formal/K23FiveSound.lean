import K23FiveData

namespace K23.Five
open Trace Triangle Wedge PoleCertificates

private theorem take_some {α : Type} {l : List α} {k i : Nat} {a : α}
    (h : (l.take k)[i]? = some a) : l[i]? = some a := by
  by_cases e : i < k
  · simpa only [List.getElem?_take_of_lt e] using h
  · have lo : ¬ i < (l.take k).length := by
      have := List.length_take_le k l
      omega
    rw [getElem?_neg (l.take k) i lo] at h
    contradiction

theorem edge_bounds {m i j : Nat} (h : (i,j) ∈ edges m) : i < j ∧ j < m := by
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,e⟩ := List.mem_map.mp ha
  cases e
  have hh := List.mem_filter.mp hb
  exact ⟨of_decide_eq_true hh.2,List.mem_range.mp hh.1⟩

theorem edge_mem {m i j : Nat} (a : i < j) (b : j < m) : (i,j) ∈ edges m :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr
    ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr b,decide_eq_true a⟩,rfl⟩⟩

theorem idx_lookup {m} (hm : m = 4 ∨ m = 5) (i j : Fin m) (h : i ≠ j) :
    (edges m)[index m i.val j.val]? = some (min i.val j.val,max i.val j.val) := by
  rcases hm with rfl|rfl
  · revert i j; decide
  · revert i j; decide

private theorem vertices_names {m} (hm : m = 4 ∨ m = 5) :
    vertices m = (List.finRange m).map Fin.val := by rcases hm with rfl|rfl <;> rfl

theorem actual_reject {n t m : Nat} (hm : m = 4 ∨ m = 5)
    (f : Fin n → Fin n → Colour) (hf : Balanced n t f)
    (p : Fin m → Fin n) (pinj : ∀ i j, p i = p j → i = j)
    (s : Labels) (w : Six.Row) (cert : check m s w)
    (tw : ∀ i j : Fin m, i.val < j.val → Cut.Twins f (label m s i.val j.val) (p i) (p j))
    (low : ∀ i j : Fin m, i.val < j.val → agreement f (p i) (p j) < t) : False := by
  have mz : 0 < m := by omega
  let ix := fun i : Nat => (⟨i % m,Nat.mod_lt _ mz⟩ : Fin m)
  have ixFin (i : Fin m) : ix i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have ixNat (i : Nat) (h : i < m) : (ix i).val = i := Nat.mod_eq_of_lt h
  let poles := fun i : Nat => p (ix i)
  let cs := fun z => (List.finRange m).map (fun i => f (p i) z)
  let ins := (edges m).map fun (i,j) => f (poles i) (poles j)
  have ordGet (z : Fin n) (i : Nat) (h : i < m) :
      (cs z)[i]? = some (f (poles i) z) := by
    unfold cs poles
    rw [List.getElem?_map, List.finRange, List.getElem?_ofFn, dif_pos h]
    change some (f (p ⟨i,h⟩) z) = _
    rw [show ix i = ⟨i,h⟩ from Fin.ext (ixNat i h)]
  have insGet (i j : Nat) (hi : i < m) (hj : j < m) (ne : i ≠ j) :
      ins[index m i j]? = some (f (poles i) (poles j)) := by
    have q := idx_lookup hm (⟨i,hi⟩ : Fin m) ⟨j,hj⟩ (fun e => ne (congrArg Fin.val e))
    unfold ins
    rw [List.getElem?_map]
    change _ at q
    rw [q]
    by_cases e : i ≤ j
    · simp [Nat.min_eq_left e,Nat.max_eq_right e]
    · simp [Nat.min_eq_right (by omega : j ≤ i),Nat.max_eq_left (by omega : j ≤ i),hf.1 (poles j) (poles i)]
  have outside (z : Fin n) (ne : ∀ i, p i ≠ z) (k : Nat) :
      partialOrdinary m s ((cs z).take k) := by
    apply List.all_eq_true.mpr
    rintro ⟨i,j⟩ hh
    have ⟨ij,jm⟩ := edge_bounds hh
    change (match ((cs z).take k)[i]?, ((cs z).take k)[j]? with
      | some a,some b => same m s i j a b
      | _,_ => true) = true
    cases ha : ((cs z).take k)[i]? <;> cases hb : ((cs z).take k)[j]? <;> try rfl
    · rename_i a b
      have ea := (take_some ha).symm.trans (ordGet z i (by omega))
      have eb := (take_some hb).symm.trans (ordGet z j jm)
      cases ea
      cases eb
      unfold same
      apply beq_iff_eq.mpr
      have hh := tw (ix i) (ix j) (by rw [ixNat i (by omega),ixNat j jm]; exact ij)
      rw [ixNat i (by omega),ixNat j jm] at hh
      exact hh z (ne _) (ne _)
  have inside (k : Nat) : partialInternal m s (ins.take k) := by
    apply List.all_eq_true.mpr
    rintro ⟨i,j⟩ hh
    have ⟨ij,jm⟩ := edge_bounds hh
    apply List.all_eq_true.mpr
    intro h hh
    have hk := List.mem_range.mp hh
    split
    · rfl
    · rename_i he
      have ih : i ≠ h := fun e => he (Or.inl e)
      have jh : j ≠ h := fun e => he (Or.inr e)
      split
      · rename_i a b ha hb
        have ea := (take_some ha).symm.trans (insGet i h (by omega) hk ih)
        have eb := (take_some hb).symm.trans (insGet j h jm hk jh)
        cases ea
        cases eb
        unfold same
        apply beq_iff_eq.mpr
        have tt := tw (ix i) (ix j) (by rw [ixNat i (by omega),ixNat j jm]; exact ij)
        rw [ixNat i (by omega),ixNat j jm] at tt
        exact tt (poles h) (fun e => ih (by
          have eq := congrArg Fin.val (pinj (ix i) (ix h) e)
          simpa only [ixNat i (by omega),ixNat h hk] using eq)) (fun e => jh (by
          have eq := congrArg Fin.val (pinj (ix j) (ix h) e)
          simpa only [ixNat j jm,ixNat h hk] using eq))
      · rfl
  have ordinaryRow (z : Fin n) (ne : ∀ i, p i ≠ z) : ordinaryGood m w (cs z) := by
    have mem := enumerate_covers (partialOrdinary m s) [] (cs z) (fun k _ => outside z ne k)
    have ll : (cs z).length = m := by simp [cs]
    simp only [List.nil_append,ll] at mem
    have hc := cert
    simp only [check,Bool.and_eq_true] at hc
    exact List.all_eq_true.mp hc.1.2 _ mem
  have internalRow : internalGood m w ins := by
    have mem := enumerate_covers (partialInternal m s) [] ins (fun k _ => inside k)
    have ll : ins.length = (edges m).length := List.length_map _
    simp only [List.nil_append,ll] at mem
    have hc := cert
    simp only [check,Bool.and_eq_true] at hc
    exact List.all_eq_true.mp hc.2 _ mem
  let mapper := fun e : Edge => (ix e.1, ix e.2)
  let es := (edges m).map mapper
  let X' := fun i : Fin m => X w i.val
  let U' := fun e : Fin m × Fin m => U m w e.1.val e.2.val
  have mapped (g : Fin m × Fin m → Int) :
      total es g = total (edges m) (fun e => g (mapper e)) := by
    simp [es,total,List.map_map,Function.comp_def]
  have rowsum (g : Nat → Int) : total (vertices m) g =
      total (List.finRange m) (fun i => g i.val) := by
    rw [vertices_names hm]
    simp [total,List.map_map,Function.comp_def]
  have mapu : total es U' = usum m w := by
    rw [mapped,usum]
    unfold total
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨i,j⟩ he
    have ⟨ij,jm⟩ := edge_bounds he
    dsimp only [U',mapper]
    rw [ixNat i (by omega),ixNat j jm]
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at cert
  refine rejects_low f hf p pinj es X' U' (by rw [mapu]; exact cert.1.1.1.1) ?_ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨⟨i,j⟩,hj,rfl⟩ := List.mem_map.mp he
    have ⟨ij,jm⟩ := edge_bounds hj
    dsimp only [U',mapper]
    rw [ixNat i (by omega),ixNat j jm]
    exact of_decide_eq_true (List.all_eq_true.mp cert.1.1.2 (i,j) hj)
  · rw [mapu]
    have h := cert.1.1.1.2
    rwa [msum,rowsum] at h
  · intro e he
    obtain ⟨⟨i,j⟩,hj,rfl⟩ := List.mem_map.mp he
    have ⟨ij,jm⟩ := edge_bounds hj
    exact low _ _ (by dsimp only [mapper]; rw [ixNat i (by omega),ixNat j jm]; exact ij)
  · intro z ne
    have h := of_decide_eq_true (ordinaryRow z ne)
    unfold ordinaryGood at *
    rw [rowsum] at h
    rw [mapped]
    have o (i : Fin m) : ordinate (cs z) i.val = f (p i) z := by
      unfold ordinate
      rw [ordGet z _ i.isLt]
      simp [poles,ixFin]
    simp only [o] at h
    have eq : (total (edges m) fun e => Wedge.diag (U m w e.1 e.2) (ordinate (cs z) e.1) (ordinate (cs z) e.2)) =
        total (edges m) (fun e => Wedge.diag (U' (mapper e)) (f (p (mapper e).1) z) (f (p (mapper e).2) z)) := by
      unfold total
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨i,j⟩ he
      have ⟨ij,jm⟩ := edge_bounds he
      dsimp only [U',mapper,ordinate]
      rw [ordGet z i (by omega),ordGet z j jm,ixNat i (by omega),ixNat j jm]
      rfl
    rw [←eq]
    exact h
  · have h := of_decide_eq_true internalRow
    unfold internalGood at h
    have innerEq (i j : Fin m) (ne : i ≠ j) : inner m ins i.val j.val = f (p i) (p j) := by
      unfold inner ordinate
      rw [insGet i.val j.val i.isLt j.isLt (fun e => ne (Fin.ext e))]
      simp [poles,ixFin]
    have left (j : Fin m) : total (vertices m) (fun i =>
        if i=j.val then 0 else X w i (inner m ins i j.val)) =
        total (List.finRange m) (fun i => weight f (p i) (X' i) (p j)) := by
      rw [rowsum]
      congr 1
      funext i
      by_cases ne : i=j
      · subst j; simp [weight]
      · have neq : p i ≠ p j := fun e => ne (pinj i j e)
        simp [Fin.val_inj,ne,weight,neq,innerEq i j ne,X']
    have right (h : Fin m) : total (edges m) (fun (i,j) =>
        if i=h.val ∨ j=h.val then 0 else Wedge.diag (U m w i j) (inner m ins i h.val) (inner m ins j h.val)) =
        total es (fun e => ordinaryCharge f (p e.1) (p e.2) (Wedge.diag (U' e)) (p h)) := by
      rw [mapped]
      unfold total
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨i,j⟩ he
      have ⟨ij,jm⟩ := edge_bounds he
      have i0 := ixNat i (by omega)
      have j0 := ixNat j jm
      dsimp only [mapper,U',ordinaryCharge]
      have E₁ : (i=h.val) ↔ ix i = h := by rw [←Fin.val_inj,i0]
      have E₂ : (j=h.val) ↔ ix j = h := by rw [←Fin.val_inj,j0]
      simp only [E₁,E₂,i0,j0]
      by_cases ei : ix i = h
      · simp [ei]
      · by_cases ej : ix j = h
        · simp [ej]
        · have ep : p (ix i) ≠ p h := fun h => ei (pinj _ _ h)
          have eq : p (ix j) ≠ p h := fun h => ej (pinj _ _ h)
          have a := innerEq (ix i) h ei
          have b := innerEq (ix j) h ej
          rw [i0] at a
          rw [j0] at b
          simp [ei,ej,ep,eq,a,b]
    rw [rowsum,rowsum] at h
    simp only [left,right,←mapu] at h
    exact h

end K23.Five
