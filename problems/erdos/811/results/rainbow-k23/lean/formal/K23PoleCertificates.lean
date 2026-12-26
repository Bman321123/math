import K23Charge
import K23Wedge

namespace K23.PoleCertificates
open Trace Triangle Wedge

private theorem sumPerm {α : Type} {a b : List α} (h : a.Perm b) (g : α → Int) :
    total a g = total b g := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [total] at ih ⊢; exact ih
  | swap i j l => simp [total]; omega
  | trans h₁ h₂ a b => exact a.trans b

private theorem distinctFin (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨by simp [Fin.succ_ne_zero], ?_⟩
    exact List.Pairwise.map Fin.succ (fun _ _ h e => h (Fin.succ_inj.mp e)) ih

private theorem totalParts {α : Type} (s : List α) (b : α → Bool) (g : α → Int) :
    total s g = total (s.filter b) g + total (s.filter fun x => !b x) g := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    change g a + total l g = _
    cases h : b a <;> simp [List.filter_cons,h,total] at ih ⊢ <;> omega

private theorem sumPoles {n m : Nat} (p : Fin m → Fin n)
    (inj : ∀ i j, p i = p j → i = j) (g : Fin n → Int) :
    total (List.finRange n) g =
      total (List.finRange m) (fun i => g (p i)) +
        total ((List.finRange n).filter (fun x => !(List.finRange m).any (fun i => p i == x))) g := by
  let b := fun x => (List.finRange m).any (fun i => p i == x)
  have perm : ((List.finRange n).filter b).Perm ((List.finRange m).map p) := by
    have nd₁ := List.Pairwise.filter b (distinctFin n)
    have nd₂ : ((List.finRange m).map p).Nodup := List.Pairwise.map p (fun i j ne eq => ne (inj i j eq)) (distinctFin m)
    have countOne (l : List (Fin n)) (nd : l.Nodup) (x : Fin n) :
        l.count x = (if x ∈ l then 1 else 0) := by
      induction l with
      | nil => simp
      | cons y l ih =>
        obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
        by_cases e : x = y
        · subst y
          simp [List.count_cons,ih nd',ne]
        · simp [List.count_cons,ih nd',e,Ne.symm e]
    apply List.perm_iff_count.mpr
    intro x
    rw [countOne _ nd₁,countOne _ nd₂]
    congr 1
    apply propext
    simp only [List.mem_filter,List.mem_map,b,List.any_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨_,j,hj,e⟩
      exact ⟨j,hj,e⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨by simp [List.finRange,List.mem_ofFn],j,hj,rfl⟩
  have e := totalParts (List.finRange n) b g
  rw [sumPerm perm g] at e
  simpa only [total,List.map_map,Function.comp_def] using e

private theorem totalMonotone {α : Type} (s : List α) (a b : α → Int)
    (h : ∀ i ∈ s, a i ≤ b i) : total s a ≤ total s b := by
  induction s with
  | nil => exact Int.le_refl _
  | cons i l ih =>
    exact Int.add_le_add (h i (by simp)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem pole_sum {n t m : Nat} (f : Fin n → Fin n → Colour) (hf : Balanced n t f)
    (p : Fin m → Fin n) (inj : ∀ i j, p i = p j → i = j)
    (es : List (Fin m × Fin m)) (X : Fin m → Colour → Int)
    (U : (Fin m × Fin m) → Colour → Colour → Int)
    (ordinary : ∀ z, (∀ i, p i ≠ z) →
      total (List.finRange m) (fun i => X i (f (p i) z)) ≤
        total es (fun e => U e (f (p e.1) z) (f (p e.2) z)))
    (internal : total (List.finRange m) (fun j =>
      total (List.finRange m) (fun i => weight f (p i) (X i) (p j))) ≤
        total (List.finRange m) (fun j =>
          total es (fun e => ordinaryCharge f (p e.1) (p e.2) (U e) (p j))) +
        total es (fun e => U e (f (p e.1) (p e.2)) (f (p e.1) (p e.2)))) :
    (t:Int) * total (List.finRange m) (fun i => total palette (X i)) ≤
      total es (fun e => charge f (p e.1) (p e.2) (U e)) := by
  let L := fun z => total (List.finRange m) (fun i => weight f (p i) (X i) z)
  let R := fun z => total es (fun e => ordinaryCharge f (p e.1) (p e.2) (U e) z)
  let extra := total es (fun e => U e (f (p e.1) (p e.2)) (f (p e.1) (p e.2)))
  have ordinarySum := totalMonotone
    ((List.finRange n).filter (fun x => !(List.finRange m).any (fun i => p i == x))) L R (by
    intro z hz
    obtain ⟨_,h⟩ := List.mem_filter.mp hz
    have ne (i : Fin m) : p i ≠ z := by
      intro e
      have a : (List.finRange m).any (fun i => p i == z) = true := List.any_eq_true.mpr ⟨i,by simp [List.finRange,List.mem_ofFn],beq_iff_eq.mpr e⟩
      simp [a] at h
    simpa [L,R,weight,ordinaryCharge,ne] using ordinary z ne)
  have sL := sumPoles p inj L
  have sR := sumPoles p inj R
  have avg : total (List.finRange n) L = (t:Int) * total (List.finRange m) (fun i => total palette (X i)) := by
    unfold L
    rw [Trace.swap]
    simp only [weight_sum f hf,Trace.lmul]
  have comps : total es (fun e => charge f (p e.1) (p e.2) (U e)) =
      total (List.finRange n) R + extra := by
    unfold R extra
    rw [Trace.swap]
    simp only [charge_eq,Trace.add]
  rw [←avg,comps,sL,sR]
  change total (List.finRange m) (fun j => L (p j)) ≤
    total (List.finRange m) (fun j => R (p j)) + extra at internal
  omega

theorem rejects_low {n t m : Nat} (f : Fin n → Fin n → Colour) (hf : Balanced n t f)
    (p : Fin m → Fin n) (inj : ∀ i j, p i = p j → i = j)
    (es : List (Fin m × Fin m)) (X : Fin m → Colour → Int)
    (u : (Fin m × Fin m) → Int)
    (pos : 0 < total es u) (nonneg : ∀ e ∈ es, 0 ≤ u e)
    (mass : total es u ≤ total (List.finRange m) (fun i => total palette (X i)))
    (low : ∀ e ∈ es, Triangle.agreement f (p e.1) (p e.2) < t)
    (ordinary : ∀ z, (∀ i, p i ≠ z) →
      total (List.finRange m) (fun i => X i (f (p i) z)) ≤
        total es (fun e => Wedge.diag (u e) (f (p e.1) z) (f (p e.2) z)))
    (internal : total (List.finRange m) (fun j =>
      total (List.finRange m) (fun i => weight f (p i) (X i) (p j))) ≤
        total (List.finRange m) (fun j =>
          total es (fun e => ordinaryCharge f (p e.1) (p e.2) (Wedge.diag (u e)) (p j))) +
        total es u) : False := by
  have hi : total es (fun e => Wedge.diag (u e) (f (p e.1) (p e.2)) (f (p e.1) (p e.2))) =
      total es u := by
    congr 1
    funext e
    simp [Wedge.diag]
  have r := pole_sum f hf p inj es X (fun e => Wedge.diag (u e)) ordinary
    (by rw [hi]; exact internal)
  have h (e : Fin m × Fin m) :
      charge f (p e.1) (p e.2) (Wedge.diag (u e)) =
        u e * (Triangle.agreement f (p e.1) (p e.2) : Int) := by
    unfold Wedge.diag Triangle.agreement
    rw [charge_diag]
  have one : ∀ e ∈ es, u e * (Triangle.agreement f (p e.1) (p e.2) : Int) ≤ u e * ((t:Int)-1) := by
    intro e he
    have b := low e he
    exact Int.mul_le_mul_of_nonneg_left (by omega) (nonneg e he)
  have v := totalMonotone es _ _ one
  simp only [h] at r
  have right : (total es fun i => u i * ((t:Int)-1)) = total es u * (t-1 : Int) := by rw [Trace.mul]
  rw [right,Int.mul_sub,Int.mul_one] at v
  have q := Int.mul_le_mul_of_nonneg_right mass (show 0 ≤ (t:Int) by omega)
  simp only [Int.mul_comm] at q r v
  omega

end K23.PoleCertificates
