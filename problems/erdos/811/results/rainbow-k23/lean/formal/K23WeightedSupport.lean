import K23Trace

namespace K23.WeightedSupport
open Trace

variable {α : Type} [DecidableEq α]

def energy (w : α → α → Int) (v : List α) : Int := pairs v w
def degree (w : α → α → Int) (v : List α) (x : α) : Int := total v (w x)

private def replace (a b : α) (v : List α) := v.map (fun x => if x = b then a else x)
private def without (b : α) (v : List α) := v.filter (· ≠ b)
private def amount (b : α) (v : List α) : Int := v.countP (· == b)

private theorem splitTotal (v : List α) (b : α) (g : α → Int) :
    total v g = total (without b v) g + amount b v * g b := by
  induction v with
  | nil => simp [total, without, amount]
  | cons x xs ih =>
    by_cases h : x = b
    · subst x
      simp [total,without,amount,List.filter_cons,List.countP_cons,Int.add_mul] at ih ⊢
      omega
    · simp [total,without,amount,List.filter_cons,List.countP_cons,h] at ih ⊢
      omega

private theorem replaceTotal (v : List α) (a b : α) (g : α → Int) :
    total (replace a b v) g = total (without b v) g + amount b v * g a := by
  unfold replace
  simp only [total,List.map_map,Function.comp_def]
  change total v (fun x => g (if x=b then a else x)) = _
  rw [splitTotal v b (fun x => g (if x=b then a else x))]
  simp only [if_true]
  congr 1
  unfold total
  congr 1
  apply List.map_congr_left
  intro x hx
  have hn := (List.mem_filter.mp hx).2
  simp only [decide_eq_true_eq] at hn
  simp [hn]

omit [DecidableEq α] in
private theorem expand (w : α → α → Int) (sym : ∀ i j, w i j = w j i)
    (v r : List α) (x : α) (k : Int)
    (h : ∀ g : α → Int, total v g = total r g + k * g x) :
    energy w v = energy w r + 2*k*degree w r x + k*k*w x x := by
  unfold energy pairs degree
  simp only [h, Trace.add, ←Trace.lmul]
  have eq : (total r fun i => w i x) = total r (w x) := by
    congr 1
    funext i
    exact sym i x
  rw [eq,Int.mul_add,Int.mul_assoc,Int.mul_assoc]
  omega

theorem merge (w : α → α → Int) (sym : ∀ i j, w i j = w j i)
    (diag : ∀ i, w i i = 0) {a b : α} (zero : w a b = 0)
    (v : List α) (deg : degree w v b ≤ degree w v a) :
    energy w v ≤ energy w (replace a b v) := by
  have old := expand w sym v (without b v) b (amount b v) (splitTotal v b)
  have new := expand w sym (replace a b v) (without b v) a (amount b v) (replaceTotal v a b)
  rw [diag,Int.mul_zero,Int.add_zero] at old new
  have hv : degree w (without b v) b ≤ degree w (without b v) a := by
    unfold degree at deg ⊢
    rw [splitTotal v b (w b),splitTotal v b (w a),diag,zero] at deg
    simpa using deg
  rw [old,new]
  have nn : 0 ≤ 2 * amount b v := by unfold amount; omega
  exact Int.add_le_add_left (Int.mul_le_mul_of_nonneg_left hv nn) _

theorem concentrate (w : α → α → Int) (sym : ∀ i j, w i j = w j i)
    (diag : ∀ i, w i i = 0) (s v : List α) (uniq : s.Nodup) (hsub : ∀ i ∈ v, i ∈ s) :
    ∃ u l : List α, u.length = v.length ∧ energy w v ≤ energy w u ∧
      (∀ i ∈ u, i ∈ l) ∧ l.Nodup ∧
      (∀ i ∈ l, ∀ j ∈ l, i ≠ j → w i j ≠ 0) := by
  have go (N : Nat) : ∀ (s v : List α), s.length ≤ N → s.Nodup →
      (∀ i ∈ v, i ∈ s) →
      ∃ u l : List α, u.length = v.length ∧ energy w v ≤ energy w u ∧
        (∀ i ∈ u, i ∈ l) ∧ l.Nodup ∧
        (∀ i ∈ l, ∀ j ∈ l, i ≠ j → w i j ≠ 0) := by
    induction N with
    | zero =>
      intro s v len nd inc
      refine ⟨v,s,rfl,Int.le_refl _,inc,nd,?_⟩
      have e : s = [] := List.length_eq_zero_iff.mp (by omega)
      simp [e]
    | succ N ih =>
      intro s v len nd inc
      by_cases h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → w i j ≠ 0
      · exact ⟨v,s,rfl,Int.le_refl _,inc,nd,h⟩
      have bad : ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ w a b = 0 := by
        apply Classical.byContradiction
        intro hd
        apply h
        intro a as b bs ne z
        exact hd ⟨a,as,b,bs,ne,z⟩
      obtain ⟨a,as,b,bs,ab,z⟩ := bad
      have step (a b : α) (as : a ∈ s) (bs : b ∈ s) (ab : a ≠ b)
          (z : w a b = 0) (d : degree w v b ≤ degree w v a) :
          ∃ u l : List α, u.length = v.length ∧ energy w v ≤ energy w u ∧
            (∀ i ∈ u, i ∈ l) ∧ l.Nodup ∧
            (∀ i ∈ l, ∀ j ∈ l, i ≠ j → w i j ≠ 0) := by
        have bf : b ∉ without b s := by simp [without]
        have dec : (without b s).length + 1 ≤ s.length := by
          have ll := List.length_filter_le (l := s) (fun x => decide (x ≠ b))
          have mm := splitTotal s b (fun _ => 1)
          simp only [constant,Int.mul_one] at mm
          have cnt : 0 < amount b s := by
            unfold amount
            exact Int.ofNat_pos.mpr (List.countP_pos_iff.mpr ⟨b,bs,by simp⟩)
          omega
        have sub (i) (hi : i ∈ replace a b v) : i ∈ without b s := by
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
          by_cases e : j=b
          · simp [e,without,as,ab]
          · simp [e,without,inc j hj]
        have dl : (without b s).length ≤ N := by omega
        obtain ⟨u,l,ul,en,sub',nd',cl⟩ := ih (without b s) (replace a b v) dl (List.Pairwise.filter _ nd) sub
        exact ⟨u,l,ul.trans (List.length_map _),Int.le_trans (merge w sym diag z v d) en,sub',nd',cl⟩
      rcases Int.le_total (degree w v b) (degree w v a) with h|h
      · exact step a b as bs ab z h
      · exact step b a bs as ab.symm ((sym b a).trans z) h
  exact go s.length s v (by omega) uniq hsub

def multiplicity (v : List α) (a : α) : Int := amount a v

private theorem nodupPoint (l : List α) (nd : l.Nodup) {a : α} (ha : a ∈ l)
    (g : α → Int) : total l (fun i => if i = a then g i else 0) = g a := by
  induction l with
  | nil => simp at ha
  | cons i l ih =>
    have n := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl|ha
    · have z : total l (fun i => if i = a then g i else 0) = 0 := by
        have ne (i : α) (hi : i ∈ l) : i ≠ a := fun h => n.1 (h ▸ hi)
        unfold total
        rw [show l.map (fun i => if i = a then g i else 0) =
          l.map (fun _ => 0) from List.map_congr_left (fun i hi => if_neg (ne i hi))]
        exact Trace.zero l
      change (if a=a then g a else 0) + total l (fun i => if i=a then g i else 0) = _
      rw [if_pos rfl,z,Int.add_zero]
    · have ne : i ≠ a := fun e => n.1 (e.symm ▸ ha)
      change (if i=a then g i else 0) + total l (fun i => if i=a then g i else 0) = _
      rw [if_neg ne,Int.zero_add,ih n.2 ha]

theorem compressTotal (l v : List α) (nd : l.Nodup) (inc : ∀ i ∈ v, i ∈ l)
    (g : α → Int) : total v g = total l (fun i => multiplicity v i * g i) := by
  induction v with
  | nil =>
    simp [total,multiplicity,amount]
    exact (Trace.zero l).symm
  | cons a v ih =>
    change g a + total v g = _
    have t := ih (fun i hi => inc i (List.mem_cons_of_mem _ hi))
    have point (i : α) : multiplicity (a::v) i * g i = multiplicity v i * g i +
        if i=a then g i else 0 := by
      by_cases e : i=a
      · subst i
        simp [multiplicity,amount,List.countP_cons,Int.add_mul,Int.add_comm]
      · simp [multiplicity,amount,List.countP_cons,e,Ne.symm e]
    simp only [point,Trace.add,nodupPoint l nd (inc a (by simp)) g,t,Int.add_comm]

theorem compressEnergy (w : α → α → Int) (l v : List α) (nd : l.Nodup)
    (inc : ∀ i ∈ v, i ∈ l) :
    energy w v = pairs l (fun i j => multiplicity v i * (multiplicity v j * w i j)) := by
  unfold energy pairs
  rw [compressTotal l v nd inc]
  congr 1
  funext i
  rw [compressTotal l v nd inc,Trace.lmul]

end K23.WeightedSupport
