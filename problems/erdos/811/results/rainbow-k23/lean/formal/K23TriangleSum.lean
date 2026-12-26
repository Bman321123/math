import K23Energy
import K23Support

/-! Summing three-pole certificates, including the three exceptional columns. -/
namespace K23.Triangle
open Trace
variable {n t : Nat}

def agree (a b c : Colour) : Int :=
  (if a=b then 1 else 0) + (if a=c then 1 else 0) + (if b=c then 1 else 0)

private theorem total_le {α : Type} (s : List α) {p q : α → Int} (h : ∀ i, p i ≤ q i) :
    total s p ≤ total s q := by
  induction s with
  | nil => exact Int.le_refl _
  | cons i is ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    exact Int.add_le_add (h i) ih

theorem except_three (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (p : Fin n → Int) (h : ∀ w, x ≠ w → y ≠ w → z ≠ w → p w ≤ 0) :
    total (List.finRange n) p ≤ p x + p y + p z := by
  have aux (w : Fin n) : p w ≤
      (if x=w then p w else 0) + (if y=w then p w else 0) + (if z=w then p w else 0) := by
    by_cases a : x=w
    · subst w; simp [xy.symm,xz.symm]
    by_cases b : y=w
    · subst w; simp [xy,yz.symm]
    by_cases c : z=w
    · subst w; simp [xz,yz]
    simpa [a,b,c] using h w a b c
  simpa only [Trace.add,delta] using total_le (List.finRange n) aux

def weight (f : Fin n → Fin n → Colour) (x : Fin n) (X : Colour → Int) (w : Fin n) :=
  if x=w then 0 else X (f x w)

theorem weight_sum (f : Fin n → Fin n → Colour) (hf : Balanced n t f)
    (x : Fin n) (X : Colour → Int) :
    total (List.finRange n) (weight f x X) = (t:Int)*total palette X := by
  have point (w : Fin n) :
      weight f x X w = total palette (fun i => edge f i x w * X i) := by
    by_cases a : x=w
    · subst w; simp [weight,edge,Trace.zero]
    rw [weight,if_neg a,←delta (f x w) X]
    congr 1
    funext i
    simp [edge,Ne.symm a]
    split <;> simp_all
  simp only [show weight f x X = _ from funext point]
  rw [swap]
  simp only [←Trace.mul,row_sum f hf,←Trace.lmul]

def same (f : Fin n → Fin n → Colour) (x y w : Fin n) : Int :=
  if x ≠ w ∧ y ≠ w ∧ f x w = f y w then 1 else 0

theorem same_sum (f : Fin n → Fin n → Colour) (x y : Fin n) :
    total (List.finRange n) (same f x y) =
      (sumSix (fun i => K23.comparison f x y i i) : Int)-1 := by
  rw [comparison_trace]
  generalize List.finRange n = s
  induction s with
  | nil => rfl
  | cons j s ih =>
    simp only [total,List.map_cons,List.sum_cons,List.countP_cons] at ih ⊢
    unfold same
    unfold same at ih
    split <;> rename_i h <;> simp [h] at ih ⊢ <;> omega

theorem triangle_sum (target : Nat) (f : Fin n → Fin n → Colour) (hf : Balanced n t f)
    (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (X Y Z : Colour → Int) (s : Int) (hs : 0 < s)
    (ordinary : ∀ w, x ≠ w → y ≠ w → z ≠ w →
      X (f x w) + Y (f y w) + Z (f z w) ≤ s * agree (f x w) (f y w) (f z w))
    (internal : let a := f x y; let b := f x z; let c := f y z
                X a + X b + Y a + Y c + Z b + Z c + ((target:Int))*s <
                (t:Int)*(total palette X + total palette Y + total palette Z) +
                  s*(3+agree a b c)) :
    target+1 ≤ sumSix (fun i => K23.comparison f x y i i) +
      sumSix (fun i => K23.comparison f x z i i) +
      sumSix (fun i => K23.comparison f y z i i) := by
  let p := fun w => weight f x X w + weight f y Y w + weight f z Z w -
      s*(same f x y w + same f x z w + same f y z w)
  have h := except_three x y z xy xz yz p (by
    intro w xw yw zw
    have hw := ordinary w xw yw zw
    simp [p,weight,same,xw,yw,zw,agree] at hw ⊢
    omega)
  have hp : p x + p y + p z =
      X (f x y) + X (f x z) + Y (f x y) + Y (f y z) + Z (f x z) + Z (f y z) -
        s * agree (f x y) (f x z) (f y z) := by
    simp [p,weight,same,xy,xz,yz,xy.symm,xz.symm,yz.symm,hf.1 y x,hf.1 z x,hf.1 z y,
      agree,Int.mul_add]
    omega
  rw [hp] at h
  unfold p at h
  rw [Trace.sub, Trace.add, Trace.add, weight_sum f hf, weight_sum f hf, weight_sum f hf,
      ←Trace.lmul, Trace.add, Trace.add, same_sum, same_sum, same_sum] at h
  dsimp only at internal
  suffices hh : (target:Int) <
      (sumSix (fun i => K23.comparison f x y i i) : Int) +
      sumSix (fun i => K23.comparison f x z i i) +
      sumSix (fun i => K23.comparison f y z i i) by omega
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hs)
  rw [Int.mul_comm _ s] at internal
  simp only [Int.mul_add,Int.mul_sub,Int.mul_one,Int.mul_comm s (3:Int)] at h internal ⊢
  omega

end K23.Triangle
