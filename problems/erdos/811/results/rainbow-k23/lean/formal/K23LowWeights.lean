import K23WeightedClique
import K23FiveConclusion

namespace K23

theorem low_weight_bound {n t : Nat} {f : Fin n → Fin n → Colour}
    (hf : Balanced n t f) (ht : 2 ≤ t) (avoid : ¬Rainbow f)
    (w : Fin n → Fin n → Int) (P : Int) (hp : 0 ≤ P)
    (sym : ∀ x y, w x y = w y x) (diag : ∀ x, w x x = 0)
    (cap : ∀ x y, w x y ≤ P)
    (low : ∀ x y, x ≠ y → w x y ≠ 0 → Triangle.agreement f x y < t)
    (triangle : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      Triangle.agreement f x y < t → Triangle.agreement f x z < t → Triangle.agreement f y z < t →
      w x y + w x z + w y z ≤ 2*P) :
    2*Trace.off w ≤ P*((n:Int)*n) := by
  have small (l : List (Fin n)) (nd : l.Nodup)
      (cl : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → w x y ≠ 0) : l.length ≤ 4 := by
    apply Nat.le_of_not_gt
    intro h
    let p := fun i : Fin 5 => l[i.val]'(by have := i.isLt; omega)
    have pi (i j : Fin 5) (e : p i=p j) : i=j := by
      apply Fin.ext
      have pd := List.pairwise_iff_getElem.mp nd
      rcases Nat.lt_trichotomy i.val j.val with h|h|h
      · exact False.elim (pd i.val j.val (by have := i.isLt; omega) (by have := j.isLt; omega) h e)
      · exact h
      · exact False.elim (pd j.val i.val (by have := j.isLt; omega) (by have := i.isLt; omega) h e.symm)
    apply Five.no_five_poles f hf ht avoid p pi
    intro i j ij
    have ne : p i ≠ p j := fun e => ij (pi i j e)
    exact low _ _ ne (cl (p i) (List.getElem_mem _) (p j) (List.getElem_mem _) ne)
  have nodup (n : Nat) : (List.finRange n).Nodup := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ,List.nodup_cons]
      refine ⟨by simp [Fin.succ_ne_zero],?_⟩
      exact List.Pairwise.map Fin.succ (fun _ _ h e => h (Fin.succ_inj.mp e)) ih
  have h := WeightedSupport.clique_average w (List.finRange n) (nodup n) P hp sym diag cap
    (fun x y z xy xz yz a b c => triangle x y z xy xz yz (low x y xy a) (low x z xz b) (low y z yz c)) small
  unfold WeightedSupport.energy at h
  rw [Trace.off_sum]
  simp only [diag,Trace.zero,Int.sub_zero]
  simpa only [List.length_finRange] using h

theorem low_score_bound {n t : Nat} {f : Fin n → Fin n → Colour}
    (hf : Balanced n t f) (ht : 2 ≤ t) (avoid : ¬Rainbow f)
    (r : Nat → Int) (P : Int) (hp : 0 ≤ P)
    (cap : ∀ k, r k ≤ P) (zero : ∀ k, t ≤ k → r k = 0)
    (tri : ∀ a b c, a < t → b < t → c < t → 2*t+2 ≤ a+b+c →
      r a+r b+r c ≤ 2*P) :
    2*Trace.off (fun x y => r (Triangle.agreement f x y)) ≤ P*((n:Int)*n) := by
  let w := fun x y => if x=y then 0 else r (Triangle.agreement f x y)
  have sym (x y : Fin n) : w x y = w y x := by
    have e : Triangle.agreement f x y = Triangle.agreement f y x := by
      unfold Triangle.agreement
      simp only [comparison_swap f x y hf]
    simp only [w,e,eq_comm]
  have cap' (x y : Fin n) : w x y ≤ P := by
    unfold w
    split
    · exact hp
    · exact cap _
  have low : ∀ x y, x ≠ y → w x y ≠ 0 → Triangle.agreement f x y < t := by
    intro x y xy active
    apply Nat.lt_of_not_ge
    intro high
    exact active (by simp [w,xy,zero _ high])
  have tr' (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
      (a : Triangle.agreement f x y < t) (b : Triangle.agreement f x z < t) (c : Triangle.agreement f y z < t) :
      w x y+w x z+w y z ≤ 2*P := by
    have h := Triangle.low_triangle f hf ht avoid x y z xy xz yz a b c
    simpa only [w,if_neg xy,if_neg xz,if_neg yz] using tri _ _ _ a b c h
  have h := low_weight_bound hf ht avoid w P hp sym (fun _ => if_pos rfl) cap' low tr'
  have ow : Trace.off w = Trace.off (fun x y => r (Triangle.agreement f x y)) := by
    apply Int.le_antisymm
    · exact Paths.off_le (by intro x y ne; simp [w,ne])
    · exact Paths.off_le (by intro x y ne; simp [w,ne])
  rwa [ow] at h

end K23
