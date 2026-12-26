import K23FivePlans
import K23FiveSound
import EightWeight
import EightWeight

namespace K23.Five
open Triangle Wedge

private theorem normalized_word_mem {a b c d e f g : Nat}
    (ha : a ∈ letters) (hb : b ∈ letters) (hc : c ∈ letters)
    (hd : d ∈ letters) (he : e ∈ letters) (hf : f ∈ letters) (hg : g ∈ letters)
    (ok : goodWord 5 [7,25,a,b,35,c,d,e,f,g]) :
    [7,25,a,b,35,c,d,e,f,g] ∈ fiveWords := by
  have ok4 : goodWord 4 [7,25,a,35,c,e] := by
    have eq (i j : Nat) (ij : i < j) (hj : j < 4) :
        label 4 [7,25,a,35,c,e] i j = label 5 [7,25,a,b,35,c,d,e,f,g] i j := by
      have ranks : (i,j) = (0,1) ∨ (i,j) = (0,2) ∨ (i,j) = (0,3) ∨
          (i,j) = (1,2) ∨ (i,j) = (1,3) ∨ (i,j) = (2,3) := by simp only [Prod.mk.injEq]; omega
      rcases ranks with h|h|h|h|h|h <;> cases h <;> rfl
    apply List.all_eq_true.mpr
    rintro ⟨i,j⟩ h
    obtain ⟨ij,jm⟩ := edge_bounds h
    apply List.all_eq_true.mpr
    intro k hk
    have kl := List.mem_range.mp hk
    by_cases jk : j < k
    · have q := List.all_eq_true.mp (List.all_eq_true.mp ok (i,j) (edge_mem ij (by omega)))
        k (List.mem_range.mpr (by omega))
      simpa only [if_pos jk,eq i j ij jm,eq i k (by omega) kl,eq j k jk kl] using q
    · simp [jk]
  have m₄ : [7,25,a,35,c,e] ∈ fourWords := by
    apply List.mem_flatMap.mpr
    refine ⟨a,ha,List.mem_flatMap.mpr ⟨c,hc,List.mem_filterMap.mpr ⟨e,he,?_⟩⟩⟩
    simp [ok4]
  apply List.mem_flatMap.mpr
  refine ⟨_,m₄,List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr ⟨d,hd,
    List.mem_flatMap.mpr ⟨f,hf,List.mem_filterMap.mpr ⟨g,hg,?_⟩⟩⟩⟩⟩
  change (if goodWord 5 [7,25,a,b,35,c,d,e,f,g] then some [7,25,a,b,35,c,d,e,f,g] else none) = _
  simp [ok]

private theorem order_cases (r : Six.Row) : order r = 4 ∨ order r = 5 := by
  unfold order
  split <;> simp

private theorem plan_sound {n t : Nat} {w : Labels} {f : Fin n → Fin n → Colour}
    (hf : Balanced n t f) (p : Fin 5 → Fin n) (pinj : ∀ i j, p i = p j → i = j)
    (low : ∀ i j : Fin 5, i ≠ j → Triangle.agreement f (p i) (p j) < t)
    (tw : ∀ i j : Fin 5, i ≠ j → Cut.Twins f (label 5 w i.val j.val) (p i) (p j))
    (hw : w ∈ fiveWords) : False := by
  obtain ⟨plan,h⟩ := plan_exists plan_table hw
  unfold validPlan at h
  have opts := (Bool.and_eq_true_iff.mp h).2
  cases eq : planCert plan with
  | none => simp [eq] at opts
  | some r =>
    rw [eq] at opts
    simp only [Bool.and_eq_true,decide_eq_true_eq] at opts
    obtain ⟨⟨iq,ij,oj⟩,hc⟩ := opts
    let q : Fin (order r) → Fin 5 := fun i => planPole plan i.val
    let pal := planPal plan
    have mem : r ∈ rows := List.mem_of_getElem? eq
    have test := List.all_eq_true.mp certificates r mem
    apply actual_reject (order_cases r) (recolour f pal) (balanced f pal hf ij oj)
      (fun i => p (q i)) (fun i j e => iq i j (pinj _ _ e))
      (rowShape (order r) r) (rowWeights (order r) r) test
    · intro i j hh
      have qe : q i ≠ q j := fun e => (Nat.ne_of_lt hh) (congrArg Fin.val (iq i j e))
      have mem : (i.val,j.val) ∈ edges (order r) :=
        List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,List.mem_map.mpr
          ⟨j.val,List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt,decide_eq_true hh⟩,rfl⟩⟩
      have send := List.all_eq_true.mp hc (i.val,j.val) mem
      exact twins f pal (tw (q i) (q j) qe) send
    · intro i j hh
      rw [counts f pal ij]
      exact low (q i) (q j) (fun e => (Nat.ne_of_lt hh) (congrArg Fin.val (iq i j e)))

private def encode (s : Fin 5 → Fin 5 → Triangle.Mask) : Labels :=
  (edges 5).map fun (i,j) => (s ⟨i%5,by omega⟩ ⟨j%5,by omega⟩).val

private theorem read_encode (s : Fin 5 → Fin 5 → Triangle.Mask) (i j : Fin 5)
    (ij : i.val < j.val) :
    label 5 (encode s) i.val j.val = s i j := by
  have h := idx_lookup (Or.inr rfl) i j (fun e => (Nat.ne_of_lt ij) (congrArg Fin.val e))
  rw [Nat.min_eq_left (Nat.le_of_lt ij),Nat.max_eq_right (Nat.le_of_lt ij)] at h
  apply Fin.ext
  change ((encode s)[index 5 i.val j.val]?).getD 0 % 64 = (s i j).val
  unfold encode
  rw [List.getElem?_map,h]
  have hi : (⟨i.val%5,by omega⟩ : Fin 5) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hj : (⟨j.val%5,by omega⟩ : Fin 5) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  dsimp only [Option.map,Option.getD]
  rw [hi,hj,Nat.mod_eq_of_lt (s i j).isLt]

private theorem encode_good (s : Fin 5 → Fin 5 → Triangle.Mask)
    (shape : ∀ i j k : Fin 5, i.val < j.val → j.val < k.val → goodShape (s i j) (s i k) (s j k)) :
    goodWord 5 (encode s) := by
  apply List.all_eq_true.mpr
  rintro ⟨i,j⟩ h
  obtain ⟨ij,jm⟩ := edge_bounds h
  apply List.all_eq_true.mpr
  intro k hk
  have km := List.mem_range.mp hk
  by_cases jk : j < k
  · rw [if_pos jk]
    have a : i < 5 := by omega
    exact (by
      rw [read_encode s ⟨i,a⟩ ⟨j,jm⟩ ij,read_encode s ⟨i,a⟩ ⟨k,km⟩ (show i < k by omega),
        read_encode s ⟨j,jm⟩ ⟨k,km⟩ jk]
      exact shape ⟨i,a⟩ ⟨j,jm⟩ ⟨k,km⟩ ij jk)
  · rw [if_neg jk]

private theorem encode_mem (s : Fin 5 → Fin 5 → Triangle.Mask)
    (mem : ∀ i j : Fin 5, i.val < j.val → s i j ∈ sides)
    (a₁ : s 0 1 = 7) (a₂ : s 0 2 = 25) (a₃ : s 1 2 = 35)
    (ok : goodWord 5 (encode s)) : encode s ∈ fiveWords := by
  have eq : encode s = [7,25,(s 0 3).val,(s 0 4).val,35,(s 1 3).val,(s 1 4).val,(s 2 3).val,(s 2 4).val,(s 3 4).val] := by
    change [(s 0 1).val,(s 0 2).val,(s 0 3).val,(s 0 4).val,(s 1 2).val,
      (s 1 3).val,(s 1 4).val,(s 2 3).val,(s 2 4).val,(s 3 4).val] = _
    rw [a₁,a₂,a₃]
    rfl
  rw [eq] at ok ⊢
  have l (i j : Fin 5) (h : i.val < j.val) : (s i j).val ∈ letters :=
    List.mem_map.mpr ⟨s i j,mem i j h,rfl⟩
  exact normalized_word_mem (l 0 3 (by decide)) (l 0 4 (by decide)) (l 1 3 (by decide))
    (l 1 4 (by decide)) (l 2 3 (by decide)) (l 2 4 (by decide)) (l 3 4 (by decide)) ok

theorem no_five_poles {n t : Nat} (f : Fin n → Fin n → Colour)
    (hf : Balanced n t f) (ht : 2 ≤ t) (avoid : ¬Rainbow f) (p : Fin 5 → Fin n)
    (pinj : ∀ i j, p i = p j → i = j)
    (low : ∀ i j : Fin 5, i ≠ j → Triangle.agreement f (p i) (p j) < t) : False := by
  have ne (i j : Fin 5) (h : i ≠ j) : p i ≠ p j := fun e => h (pinj i j e)
  obtain ⟨a,ha,ta⟩ := Triangle.oriented f hf avoid (ne 0 1 (by decide)) (low 0 1 (by decide))
  obtain ⟨b,hb,tb⟩ := Triangle.oriented f hf avoid (ne 0 2 (by decide)) (low 0 2 (by decide))
  obtain ⟨c,hc,tc⟩ := Triangle.oriented f hf avoid (ne 1 2 (by decide)) (low 1 2 (by decide))
  have T := low_triangle_shape f hf ht avoid (p 0) (p 1) (p 2) (ne 0 1 (by decide))
    (ne 0 2 (by decide)) (ne 1 2 (by decide)) (low 0 1 (by decide)) (low 0 2 (by decide))
    (low 1 2 (by decide)) ha hb hc ta tb tc
  obtain ⟨pal,ii,oo,pa,pb,pc⟩ := normalize_shape ha hb hc T
  let g := recolour f pal
  have hg := balanced f pal hf ii oo
  have ga := avoids f pal avoid ii
  have lg (i j : Fin 5) (h : i ≠ j) : agreement g (p i) (p j) < t := by
    change agreement (recolour f pal) (p i) (p j) < t
    rw [counts f pal ii]
    exact low i j h
  have chooseSide (i j : Fin 5) :
      ∃ s ∈ sides, (i ≠ j → Cut.Twins g s (p i) (p j)) ∧
        ((i,j) = (0,1) → s=7) ∧ ((i,j) = (0,2) → s=25) ∧ ((i,j) = (1,2) → s=35) := by
    by_cases e : (i,j) = (0,1)
    · cases e
      exact ⟨7,by decide,fun _ => twins f pal ta pa,fun _ => rfl,by decide,by decide⟩
    by_cases e' : (i,j) = (0,2)
    · cases e'
      exact ⟨25,by decide,fun _ => twins f pal tb pb,by decide,fun _ => rfl,by decide⟩
    by_cases e'' : (i,j) = (1,2)
    · cases e''
      exact ⟨35,by decide,fun _ => twins f pal tc pc,by decide,by decide,fun _ => rfl⟩
    by_cases h : i=j
    · exact ⟨7,by decide,fun e => False.elim (e h),fun eq => False.elim (e eq),
        fun eq => False.elim (e' eq),fun eq => False.elim (e'' eq)⟩
    obtain ⟨s,hs,tw⟩ := Triangle.oriented g hg ga (ne i j h) (lg i j h)
    exact ⟨s,hs,fun _ => tw,fun eq => False.elim (e eq),
      fun eq => False.elim (e' eq),fun eq => False.elim (e'' eq)⟩
  let s := fun i j => Classical.choose (chooseSide i j)
  have facts (i j) := Classical.choose_spec (chooseSide i j)
  let w := encode s
  have mem : w ∈ fiveWords := by
    apply encode_mem s (fun i j _ => (facts i j).1) ((facts 0 1).2.2.1 rfl)
      ((facts 0 2).2.2.2.1 rfl) ((facts 1 2).2.2.2.2 rfl)
    apply encode_good s
    intro i j k a b
    have ij : i ≠ j := fun e => (Nat.ne_of_lt a) (congrArg Fin.val e)
    have ik : i ≠ k := fun e => (Nat.ne_of_lt (Nat.lt_trans a b)) (congrArg Fin.val e)
    have jk : j ≠ k := fun e => (Nat.ne_of_lt b) (congrArg Fin.val e)
    exact low_triangle_shape g hg ht ga (p i) (p j) (p k) (ne i j ij) (ne i k ik) (ne j k jk)
      (lg i j ij) (lg i k ik) (lg j k jk) (facts i j).1 (facts i k).1 (facts j k).1
      ((facts i j).2.1 ij) ((facts i k).2.1 ik) ((facts j k).2.1 jk)
  apply plan_sound hg p pinj lg _ mem
  intro i j h
  rcases Nat.lt_or_gt_of_ne (fun e => h (Fin.ext e)) with ij|ji
  · rw [read_encode s i j ij]
    exact (facts i j).2.1 h
  · have eq : label 5 w i.val j.val = label 5 w j.val i.val := by
      apply Fin.ext
      change (w[index 5 i.val j.val]?).getD 0 % 64 = (w[index 5 j.val i.val]?).getD 0 % 64
      unfold index
      rw [Nat.min_comm,Nat.max_comm]
    rw [eq,read_encode s j i ji]
    exact fun z iz jz => ((facts j i).2.1 h.symm z jz iz).symm

end K23.Five

namespace K23.DegreeEight

theorem no_low_five : NoLowFive := by
  intro f hf avoid l nd hl
  apply Nat.le_of_not_gt
  intro h
  let p := fun i : Fin 5 => l[i.val]'(by have := i.isLt; omega)
  have pi (i j : Fin 5) (e : p i = p j) : i = j := by
    apply Fin.ext
    have pd := List.pairwise_iff_getElem.mp nd
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · exact False.elim (pd i.val j.val (by have := i.isLt; omega) (by have := j.isLt; omega) h e)
    · exact h
    · exact False.elim (pd j.val i.val (by have := j.isLt; omega) (by have := i.isLt; omega) h e.symm)
  have low (i j : Fin 5) (ne : i ≠ j) : Triangle.agreement f (p i) (p j) < 8 :=
    hl (p i) (List.getElem_mem _) (p j) (List.getElem_mem _) (fun e => ne (pi i j e))
  exact Five.no_five_poles f hf (by decide) avoid p pi low

theorem degree_eight (f : Coloring) (hf : Balanced 49 8 f) : Rainbow f :=
  degree_eight_of_no_five no_low_five f hf

end K23.DegreeEight
