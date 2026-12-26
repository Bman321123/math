import TenFinal
import K23FiveConclusion
import TenResidualCuts
import K23WeightedSupport

namespace K23.DegreeTen
open Trace WeightedSupport

def residualWeight (f : Coloring) (x y : V) : Int := if x = y then 0 else residual f x y

def NoLowFive : Prop :=
  ∀ f : Coloring, Balanced 61 10 f → ¬ Rainbow f →
    ∀ l : List V, l.Nodup → (∀ i ∈ l, ∀ j ∈ l, i ≠ j → count f i j < 10) → l.length ≤ 4

private theorem positiveLabel {k : Nat} (pos : 0 < k) (hi : k < 10) : k ∈ positiveLabels := by
  exact List.mem_range'_1.mpr ⟨pos,hi⟩

private theorem triCount {f : Coloring} (hf : Balanced 61 10 f) (avoid : ¬ Rainbow f)
    {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h₁ : count f a b < 10) (h₂ : count f a c < 10) (h₃ : count f b c < 10) :
    22 ≤ count f a b + count f a c + count f b c :=
  Triangle.low_triangle f hf (by decide) avoid a b c ab ac bc h₁ h₂ h₃

private def loads (v l : List V) (i : Fin 4) : Int :=
  ((l.map (multiplicity v))[i.val]?).getD 0

private theorem loads_nonneg (v l : List V) (i : Fin 4) : 0 ≤ loads v l i := by
  unfold loads
  rw [List.getElem?_map]
  cases h : l[i.val]? with
  | none => exact Int.le_refl 0
  | some x =>
    change 0 ≤ multiplicity v x
    exact Int.ofNat_nonneg _

private theorem symWeight {f : Coloring} (hf : Balanced 61 10 f) (x y : V) :
    residualWeight f x y = residualWeight f y x := by
  simp only [residualWeight,residual,count_sym hf x y,ne_comm,eq_comm]

set_option maxHeartbeats 1860000 in
private theorem compressedBound {f : Coloring} (hf : Balanced 61 10 f) (avoid : ¬ Rainbow f)
    (u l : List V) (ul : u.length = 61) (nd : l.Nodup) (inc : ∀ x ∈ u, x ∈ l)
    (cl : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → count f i j < 10) (sz : l.length ≤ 4) :
    WeightedSupport.energy (residualWeight f) u ≤ 1860 * (residualCap : Int) := by
  have one := compressTotal l u nd inc (fun _ => 1)
  simp only [constant,Int.mul_one,ul,Int.mul_one] at one
  have e := compressEnergy (residualWeight f) l u nd inc
  have low (a b : V) (ha : a ∈ l) (hb : b ∈ l) (ab : a ≠ b) :
      count f a b ∈ positiveLabels := positiveLabel (count_pos f a b) (cl a ha b hb ab)
  have weight (a b : V) (ab : a ≠ b) : residualWeight f a b = residualCount (count f a b) :=
    if_neg ab
  have weight' (a b : V) (ab : a ≠ b) : residualWeight f b a = residualCount (count f a b) :=
    (symWeight hf b a).trans (weight a b ab)
  have diag (a : V) : residualWeight f a a = 0 := by simp [residualWeight]
  cases l with
  | nil => simp [total] at one
  | cons a l =>
    cases l with
    | nil =>
      simp only [pairs,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add,diag] at e
      rw [e]
      decide
    | cons b l =>
      cases l with
      | nil =>
        have ab : a ≠ b := (List.nodup_cons.mp nd).1 ∘ List.mem_singleton.mpr
        obtain ⟨w,_,cw⟩ := two_cuts (cl a (by simp) b (by simp) ab)
        have mass : loads u [a,b] 0 + loads u [a,b] 1 + loads u [a,b] 2 + loads u [a,b] 3 = 61 := by
          change multiplicity u a + multiplicity u b + 0 + 0 = _
          change _ = multiplicity u a + (multiplicity u b + 0) at one
          omega
        have r := cut_mixture_bound (labels [count f a b,0,0,0,0,0]) _ (loads_nonneg u [a,b]) mass cw
        change 2*(residualCount (count f a b) * (multiplicity u a * multiplicity u b) + 0) ≤ _ at r
        simp only [pairs,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add,diag,weight a b ab,weight' a b ab,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at e
        simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at r
        omega
      | cons c l =>
        cases l with
        | nil =>
          have m₁ := List.nodup_cons.mp nd
          have m₂ := List.nodup_cons.mp m₁.2
          have ab : a ≠ b := fun e => m₁.1 (by simp [e])
          have ac : a ≠ c := fun e => m₁.1 (by simp [e])
          have bc : b ≠ c := fun e => m₂.1 (by simp [e])
          have ha := low a b (by simp) (by simp) ab
          have hb := low a c (by simp) (by simp) ac
          have hc := low b c (by simp) (by simp) bc
          obtain ⟨w,_,cw⟩ := three_cuts ha hb hc
            (triCount hf avoid ab ac bc (cl a (by simp) b (by simp) ab)
             (cl a (by simp) c (by simp) ac) (cl b (by simp) c (by simp) bc))
          have mass : loads u [a,b,c] 0 + loads u [a,b,c] 1 + loads u [a,b,c] 2 + loads u [a,b,c] 3 = 61 := by
            change multiplicity u a + multiplicity u b + multiplicity u c + 0 = _
            change _ = multiplicity u a + (multiplicity u b + (multiplicity u c + 0)) at one
            omega
          have r := cut_mixture_bound (labels [count f a b,count f a c,0,count f b c,0,0]) _
            (loads_nonneg u [a,b,c]) mass cw
          change 2*(residualCount (count f a b)*(multiplicity u a * multiplicity u b) +
            (residualCount (count f a c)*(multiplicity u a * multiplicity u c) +
            (residualCount 0*(multiplicity u a * 0) +
            (residualCount (count f b c)*(multiplicity u b * multiplicity u c) +
            (residualCount 0*(multiplicity u b * 0) + (residualCount 0*(multiplicity u c * 0) + 0)))))) ≤ _ at r
          simp only [Int.mul_zero,Int.add_zero,Int.zero_add] at r
          simp only [pairs,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add,diag,weight a b ab,weight' a b ab,weight a c ac,weight' a c ac,
            weight b c bc,weight' b c bc,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at e
          simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at r
          omega
        | cons d l =>
          have eq : l = [] := List.length_eq_zero_iff.mp (by change l.length+4 ≤ 4 at sz; omega)
          subst l
          have m₁ := List.nodup_cons.mp nd
          have m₂ := List.nodup_cons.mp m₁.2
          have m₃ := List.nodup_cons.mp m₂.2
          have ab : a ≠ b := fun e => m₁.1 (by simp [e])
          have ac : a ≠ c := fun e => m₁.1 (by simp [e])
          have ad : a ≠ d := fun e => m₁.1 (by simp [e])
          have bc : b ≠ c := fun e => m₂.1 (by simp [e])
          have bd : b ≠ d := fun e => m₂.1 (by simp [e])
          have cd : c ≠ d := fun e => m₃.1 (by simp [e])
          have h₁ := cl a (by simp) b (by simp) ab
          have h₂ := cl a (by simp) c (by simp) ac
          have h₃ := cl a (by simp) d (by simp) ad
          have h₄ := cl b (by simp) c (by simp) bc
          have h₅ := cl b (by simp) d (by simp) bd
          have h₆ := cl c (by simp) d (by simp) cd
          obtain ⟨w,_,cw⟩ := four_cuts
            (positiveLabel (count_pos f a b) h₁) (positiveLabel (count_pos f a c) h₂)
            (positiveLabel (count_pos f a d) h₃) (positiveLabel (count_pos f b c) h₄)
            (positiveLabel (count_pos f b d) h₅) (positiveLabel (count_pos f c d) h₆)
            (triCount hf avoid ab ac bc h₁ h₂ h₄) (triCount hf avoid ab ad bd h₁ h₃ h₅)
            (triCount hf avoid ac ad cd h₂ h₃ h₆) (triCount hf avoid bc bd cd h₄ h₅ h₆)
          have mass : loads u [a,b,c,d] 0 + loads u [a,b,c,d] 1 + loads u [a,b,c,d] 2 + loads u [a,b,c,d] 3 = 61 := by
            change multiplicity u a + multiplicity u b + multiplicity u c + multiplicity u d = _
            change _ = multiplicity u a + (multiplicity u b + (multiplicity u c + (multiplicity u d + 0))) at one
            omega
          have r := cut_mixture_bound (labels [count f a b,count f a c,count f a d,count f b c,count f b d,count f c d]) _
            (loads_nonneg u [a,b,c,d]) mass cw
          change 2*(residualCount (count f a b)*(multiplicity u a * multiplicity u b) +
            (residualCount (count f a c)*(multiplicity u a * multiplicity u c) +
            (residualCount (count f a d)*(multiplicity u a * multiplicity u d) +
            (residualCount (count f b c)*(multiplicity u b * multiplicity u c) +
            (residualCount (count f b d)*(multiplicity u b * multiplicity u d) +
            (residualCount (count f c d)*(multiplicity u c * multiplicity u d) + 0)))))) ≤ _ at r
          simp only [Int.add_zero] at r
          simp only [pairs,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add,diag,weight a b ab,weight' a b ab,weight a c ac,weight' a c ac,
            weight b c bc,weight' b c bc,weight a d ad,weight' a d ad,weight b d bd,weight' b d bd,
            weight c d cd,weight' c d cd,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at e
          simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at r
          omega

theorem residual_bound_of_no_five (noFive : NoLowFive) : ResidualBound := by
  intro f hf avoid
  let v := List.finRange 61
  have nodup (n : Nat) : (List.finRange n).Nodup := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ, List.nodup_cons]
      refine ⟨by simp [Fin.succ_ne_zero], ?_⟩
      exact List.Pairwise.map Fin.succ (fun _ _ h e => h (Fin.succ_inj.mp e)) ih
  have nd : v.Nodup := nodup _
  obtain ⟨u,l,ul,en,inc,uniq,cl⟩ := concentrate (residualWeight f) (symWeight hf)
    (fun x => if_pos rfl) v v nd (fun _ hi => hi)
  have low (i) (hi : i ∈ l) (j) (hj : j ∈ l) (ne : i ≠ j) : count f i j < 10 := by
    by_cases h : count f i j < 10
    · exact h
    · have p := cl i hi j hj ne
      simp [residualWeight,ne,residual,residual_zero _ (by omega : 10 ≤ count f i j)] at p
  have b := compressedBound hf avoid u l (ul.trans List.length_finRange) uniq inc low
    (noFive f hf avoid l uniq low)
  have ee : WeightedSupport.energy (residualWeight f) v = off (residual f) := by
    unfold WeightedSupport.energy v
    rw [off_sum]
    unfold pairs
    rw [←Trace.sub]
    congr 1
    funext i
    have h : total (List.finRange 61) (residualWeight f i) =
        total (List.finRange 61) (residual f i) - residual f i i := by
      unfold residualWeight
      have eq (j : V) : (if i=j then 0 else residual f i j) =
          residual f i j - (if i=j then residual f i j else 0) := by
        split <;> omega
      simp only [eq,Trace.sub]
      congr 1
      exact Trace.delta i (residual f i)
    exact h
  unfold residualCap at b
  rw [ee] at en
  omega

theorem degree_ten_of_no_five (noFive : NoLowFive)
    (f : Coloring) (hf : Balanced 61 10 f) : Rainbow f :=
  degree_ten_of (residual_bound_of_no_five noFive) f hf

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
  have low (i j : Fin 5) (ne : i ≠ j) : Triangle.agreement f (p i) (p j) < 10 :=
    hl (p i) (List.getElem_mem _) (p j) (List.getElem_mem _) (fun e => ne (pi i j e))
  exact Five.no_five_poles f hf (by decide) avoid p pi low

theorem degree_ten (f : Coloring) (hf : Balanced 61 10 f) : Rainbow f :=
  degree_ten_of_no_five no_low_five f hf

end K23.DegreeTen
