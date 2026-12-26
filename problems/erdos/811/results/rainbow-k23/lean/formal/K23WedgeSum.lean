import K23TriangleSum

/-! Summation of linear certificates on three poles with arbitrary pair scores. -/
namespace K23.Wedge
open Trace Triangle

variable {n t : Nat}

def charge (f : Fin n → Fin n → Colour) (x y : Fin n) (U : Colour → Colour → Int) :=
  pairs palette (fun i j => (K23.comparison f x y i j : Int) * U i j)

def ordinaryCharge (f : Fin n → Fin n → Colour) (x y : Fin n)
    (U : Colour → Colour → Int) (w : Fin n) : Int :=
  if x ≠ w ∧ y ≠ w then U (f x w) (f y w) else 0

private theorem single (U : Colour → Colour → Int) (a b : Colour) :
    pairs palette (fun i j => if a=i ∧ b=j then U i j else 0) = U a b := by
  unfold pairs
  rw [←delta a (fun i => U i b)]
  congr 1
  funext i
  by_cases h : a=i
  · simp only [h, true_and, if_true]
    exact delta b (U i)
  · simp only [h, false_and, if_false, Trace.zero]

theorem charge_eq (f : Fin n → Fin n → Colour) (x y : Fin n)
    (U : Colour → Colour → Int) :
    charge f x y U = total (List.finRange n) (ordinaryCharge f x y U) +
      U (f x y) (f x y) := by
  have d (i j : Colour) :
      (K23.comparison f x y i j : Int) * U i j =
      (rawCount f x y i j : Int) * U i j +
      (if f x y=i ∧ f x y=j then U i j else 0) := by
    unfold K23.comparison
    by_cases a : f x y=i
    · subst i; by_cases b : f x y=j <;> simp [b,Int.add_mul]
    · simp [a]
  have rawEq : pairs palette (fun i j => (rawCount f x y i j : Int) * U i j) =
      total (List.finRange n) (ordinaryCharge f x y U) := by
    unfold rawCount
    generalize List.finRange n = s
    induction s with
    | nil => simp [pairs,Trace.zero]; rfl
    | cons w ws ih =>
      have decomp (i j : Colour) :
          (((w :: ws).countP fun z => decide (x ≠ z ∧ y ≠ z ∧ f x z = i ∧ f y z = j) : Nat) : Int) * U i j =
          ((ws.countP fun z => decide (x ≠ z ∧ y ≠ z ∧ f x z = i ∧ f y z = j) : Nat) : Int) * U i j +
          (if x ≠ w ∧ y ≠ w ∧ f x w = i ∧ f y w = j then U i j else 0) := by
        rw [List.countP_cons]
        by_cases h : x ≠ w ∧ y ≠ w ∧ f x w = i ∧ f y w = j
        · simp only [decide_eq_true_eq,if_pos h,Int.natCast_add,Int.add_mul]; simp
        · simp only [decide_eq_true_eq,if_neg h]; simp
      simp only [pairs,decomp,Trace.add] at ih ⊢
      rw [ih]
      change _ + pairs palette _ = ordinaryCharge f x y U w + total ws _
      by_cases h : x ≠ w ∧ y ≠ w
      · rw [Int.add_comm]
        congr 1
        simp only [ordinaryCharge, ←and_assoc, h, true_and, if_true]
        simp [h.1,h.2,single]
      · rw [ordinaryCharge,if_neg h]
        simp only [←and_assoc,h,false_and,if_false,pairs,Trace.zero,Int.add_zero,Int.zero_add]
  unfold charge
  simp only [pairs,d,Trace.add]
  rw [←rawEq, ←single U (f x y) (f x y)]
  rfl

theorem wedge_sum (f : Fin n → Fin n → Colour) (hf : Balanced n t f)
    (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (X Y Z : Colour → Int) (U V W : Colour → Colour → Int) (h : Int)
    (ordinary : ∀ w, x ≠ w → y ≠ w → z ≠ w →
      X (f x w) + Y (f y w) + Z (f z w) ≤
      U (f x w) (f y w) + V (f x w) (f z w) + W (f y w) (f z w))
    (internal : let a := f x y; let b := f x z; let c := f y z
                X a + X b + Y a + Y c + Z b + Z c + h ≤
                U a a + U b c + V b b + V a c + W c c + W a b) :
    (t:Int)*(total palette X + total palette Y + total palette Z) + h ≤
    charge f x y U + charge f x z V + charge f y z W := by
  let p := fun w => weight f x X w + weight f y Y w + weight f z Z w -
      (ordinaryCharge f x y U w + ordinaryCharge f x z V w + ordinaryCharge f y z W w)
  have bound := except_three x y z xy xz yz p (by
    intro w xw yw zw
    have hw := ordinary w xw yw zw
    simp [p,weight,ordinaryCharge,xw,yw,zw] at hw ⊢
    omega)
  have hp : p x + p y + p z =
      X (f x y) + X (f x z) + Y (f x y) + Y (f y z) + Z (f x z) + Z (f y z) -
      (U (f x z) (f y z) + V (f x y) (f y z) + W (f x y) (f x z)) := by
    simp [p,weight,ordinaryCharge,xy,xz,yz,xy.symm,xz.symm,yz.symm,
      hf.1 y x,hf.1 z x,hf.1 z y]
    omega
  rw [hp] at bound
  unfold p at bound
  simp only [Trace.sub,Trace.add,weight_sum f hf] at bound
  dsimp only at internal
  simp only [charge_eq,Int.mul_add]
  omega

end K23.Wedge
