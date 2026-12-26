import K23WeightedSupport
import K23WeightedCuts

namespace K23.WeightedSupport
open Trace
variable {α : Type} [DecidableEq α]

private theorem mult_nonneg (v : List α) (x : α) : 0 ≤ multiplicity v x :=
  Int.ofNat_nonneg _

theorem clique_average (w : α → α → Int) (v : List α) (nd : v.Nodup) (P : Int)
    (hp : 0 ≤ P) (sym : ∀ x y, w x y = w y x)
    (diag : ∀ x, w x x = 0) (cap : ∀ x y, w x y ≤ P)
    (triangle : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      w x y ≠ 0 → w x z ≠ 0 → w y z ≠ 0 → w x y+w x z+w y z ≤ 2*P)
    (small : ∀ l : List α, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, x ≠ y → w x y ≠ 0) → l.length ≤ 4) :
    2 * energy w v ≤ P * ((v.length : Int)*(v.length : Int)) := by
  obtain ⟨u,l,ul,ineq,inc,nd,cl⟩ := concentrate w sym diag v v nd (fun _ h => h)
  have len := small l nd cl
  have eng := compressEnergy w l u nd inc
  have mass := compressTotal l u nd inc (fun _ => 1)
  simp only [constant,Int.mul_one,ul] at mass
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left ineq (by decide))
  cases l with
  | nil =>
    simp only [pairs,total,List.map_nil,List.sum_nil] at eng
    rw [eng,Int.mul_zero]
    exact Int.mul_nonneg hp (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _))
  | cons a l =>
    cases l with
    | nil =>
      simp only [pairs,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,diag,Int.mul_zero,Int.add_zero,Int.zero_add] at eng
      rw [eng,Int.mul_zero]
      exact Int.mul_nonneg hp (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _))
    | cons b l =>
      cases l with
      | nil =>
        have mass : multiplicity u a+multiplicity u b+0+0 = (v.length : Int) := by
          simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at mass
          omega
        have n01 : a ≠ b := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
        have edge01 := cap a b
        have h := WeightedCuts.bound (P := P) (a := w a b) (b := 0) (c := 0) (d := 0) (e := 0) (f := 0)
          (p := multiplicity u a) (q := multiplicity u b) (r := 0) (s := 0)
          hp (cap a b) hp hp hp hp hp
          (by omega) (by omega) (by omega) (by omega)
          (mult_nonneg _ _) (mult_nonneg _ _) (Int.le_refl 0) (Int.le_refl 0)
        rw [mass] at h
        simp only [pairs,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,diag,
        Int.mul_zero,Int.add_zero,Int.zero_add,sym b a,
        Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at eng
        try simp only [Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add] at h
        omega
      | cons c l =>
        cases l with
        | nil =>
          have mass : multiplicity u a+multiplicity u b+multiplicity u c+0 = (v.length : Int) := by
            simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at mass
            omega
          have n01 : a ≠ b := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
          have n02 : a ≠ c := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
          have n12 : b ≠ c := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [eq])
          have edge01 := cap a b
          have edge02 := cap a c
          have edge12 := cap b c
          have h := WeightedCuts.bound (P := P) (a := w a b) (b := w a c) (c := 0) (d := w b c) (e := 0) (f := 0)
            (p := multiplicity u a) (q := multiplicity u b) (r := multiplicity u c) (s := 0)
            hp (cap a b) (cap a c) hp (cap b c) hp hp
            (triangle a b c n01 n02 n12
              (cl a (by simp) b (by simp) n01)
              (cl a (by simp) c (by simp) n02)
              (cl b (by simp) c (by simp) n12)) (by omega) (by omega) (by omega)
            (mult_nonneg _ _) (mult_nonneg _ _) (mult_nonneg _ _) (Int.le_refl 0)
          rw [mass] at h
          simp only [pairs,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,diag,
            Int.mul_zero,Int.add_zero,Int.zero_add,sym b a,sym c a,sym c b,
            Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at eng
          try simp only [Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add] at h
          omega
        | cons d tail =>
          have empty : tail = [] := List.length_eq_zero_iff.mp (by change tail.length+4 ≤ 4 at len; omega)
          subst tail
          have mass : multiplicity u a+multiplicity u b+multiplicity u c+multiplicity u d = (v.length : Int) := by
            simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at mass
            omega
          have n01 : a ≠ b := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
          have n02 : a ≠ c := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
          have n03 : a ≠ d := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
          have n12 : b ≠ c := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [eq])
          have n13 : b ≠ d := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [eq])
          have n23 : c ≠ d := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).1 (by simp [eq])
          have h := WeightedCuts.bound (P := P) (a := w a b) (b := w a c) (c := w a d) (d := w b c) (e := w b d) (f := w c d)
            (p := multiplicity u a) (q := multiplicity u b) (r := multiplicity u c) (s := multiplicity u d)
            hp (cap a b) (cap a c) (cap a d) (cap b c) (cap b d) (cap c d)
            (triangle a b c n01 n02 n12
              (cl a (by simp) b (by simp) n01)
              (cl a (by simp) c (by simp) n02)
              (cl b (by simp) c (by simp) n12)) (triangle a b d n01 n03 n13
              (cl a (by simp) b (by simp) n01)
              (cl a (by simp) d (by simp) n03)
              (cl b (by simp) d (by simp) n13)) (triangle a c d n02 n03 n23
              (cl a (by simp) c (by simp) n02)
              (cl a (by simp) d (by simp) n03)
              (cl c (by simp) d (by simp) n23)) (triangle b c d n12 n13 n23
              (cl b (by simp) c (by simp) n12)
              (cl b (by simp) d (by simp) n13)
              (cl c (by simp) d (by simp) n23))
            (mult_nonneg _ _) (mult_nonneg _ _) (mult_nonneg _ _) (mult_nonneg _ _)
          rw [mass] at h
          simp only [pairs,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,diag,
            Int.mul_zero,Int.add_zero,Int.zero_add,sym b a,sym c a,sym d a,sym c b,sym d b,sym d c,
            Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at eng
          try simp only [Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add] at h
          omega

end K23.WeightedSupport
