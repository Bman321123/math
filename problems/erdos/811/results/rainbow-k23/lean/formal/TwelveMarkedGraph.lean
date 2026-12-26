import K23Marked

namespace K23.Paths

variable {α : Type}

private theorem constSum (v : List α) (k : Nat) :
    total v (fun _ => k) = v.length*k := by
  induction v <;> simp_all [total,Nat.add_mul,Nat.add_comm]

theorem markedGraphTwelve (v : List α) (size : v.length = 73)
    (E M : α → α → Bool)
    (sym : ∀ x y, E x y = E y x) (ms : ∀ x y, M x y = M y x)
    (sub : ∀ x y, M x y → E x y)
    (free : ∀ x y z, E x y → E x z → E y z → False)
    (localCap : ∀ x y, M x y → degree v E x + degree v E y ≤ 15) :
    30 * total v (degree v E) + 116 * total v (degree v M) ≤ 15 * 73^2 := by
  let d := degree v E
  let r := degree v M
  let S := fun x => if 0 < r x then 1 else 0
  let U := fun x => if 0 < r x then 0 else 1
  let R := fun x y => E x y && (r x == 0) && (r y == 0)
  let A := fun x y => if E x y then S x else 0
  let a := fun x => total v (A x)
  have sr (x y : α) : R x y = R y x := by simp [R,sym x y,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]
  have rm := restrictedMantel v R U sr (by
    intro x y h
    simp [R] at h
    simp [U,h.1.2]) (by
    intro x y z xy xz yz
    simp [R] at xy xz yz
    exact free x y z xy.1.1 xz.1.1 yz.1.1)
  have part : total v U + total v S = 73 := by
    rw [← add]
    have h : (fun x => U x + S x) = fun _ => 1 := by
      funext x; unfold U S; split <;> rfl
    rw [h,constSum,size]
  have le (x : α) : r x ≤ d x := by
    apply mono
    intro y _
    by_cases h : M x y
    · simp [h,sub x y h]
    simp [h]
  have act (x : α) : a x = if 0 < r x then d x else 0 := by
    by_cases h : 0 < r x
    · simp [a,A,S,h,d,degree]
    simp [a,A,S,h,constSum]
  have small (x : α) (hx : x ∈ v) : a x ≤ 15 * S x := by
    rw [act]
    by_cases h : 0 < r x
    · have ex : ∃ y, M x y := by
        by_cases e : ∃ y, M x y
        · exact e
        have z : r x ≤ total v (fun _ => 0) := by
          apply mono
          intro y _
          simp [show ¬ M x y from fun f => e ⟨y,f⟩]
        rw [constSum,Nat.mul_zero] at z
        omega
      obtain ⟨y,hy⟩ := ex
      simp [S,h]
      exact Nat.le_trans (Nat.le_add_right _ _) (localCap x y hy)
    simp [h]
  have suba : total v r ≤ total v a := by
    apply mono
    intro x _
    rw [act]
    have := le x
    split <;> omega
  let p := fun x => 15 * S x - a x
  have upper := capacity (v:=v) M ms p (by
    intro x y _ hy h
    have hr : 0 < r x := positive hy h
    have l := le y
    have b : d x + d y ≤ 15 := localCap x y h
    unfold p
    rw [act]
    simp only [S,hr,if_true]
    change r y ≤ 15 * 1 - d x
    omega)
  have joint : total v p + total v a ≤ 15 * total v S := by
    rw [← add, ← mul]
    apply mono
    intro x hx
    have := small x hx
    unfold p
    omega
  have coverE : total v d + total v r ≤ total v (degree v R) + total v a + total v a := by
    conv => rhs; arg 2; unfold a; rw [transpose]
    unfold d r degree a
    rw [← add, ← add, ← add]
    apply mono
    intro x hx
    rw [← add, ← add, ← add]
    apply mono
    intro y hy
    by_cases m : M x y
    · have px : 0 < r x := positive hy m
      have py : 0 < r y := positive hx ((ms x y) ▸ m)
      simp [m,A,S,px,py,sub x y m,sym y x]
    simp only [A,R,m,if_false,S,sym y x]
    by_cases e : E x y <;> by_cases h : r x = 0 <;> by_cases g : r y = 0 <;>
      simp [e,h,g,Nat.pos_of_ne_zero] <;> omega
  have limit : total v U * total v U ≤ 73 * total v U :=
    Nat.mul_le_mul_right _ (by omega)
  change total v r ≤ total v p at upper
  let pp := fun x => 15*S x - r x
  have half := capacity (v := v) M ms pp (by
    intro x y _ hy h
    have hr : 0 < r x := positive hy h
    have xx := le x
    have yy := le y
    have cap : d x + d y ≤ 15 := localCap x y h
    unfold pp
    simp only [S,hr,if_true]
    change r y ≤ 15*1-r x
    omega)
  have ppSum : total v pp + total v r ≤ 15 * total v S := by
    rw [← add, ← mul]
    apply mono
    intro x hx
    by_cases h : 0 < r x
    · have l : r x ≤ d x := le x
      have s : a x ≤ 15*S x := small x hx
      rw [act,if_pos h] at s
      simp only [S,h,if_true,Nat.mul_one] at s
      change 15*S x-r x+r x ≤ 15*S x
      simp only [S,h,if_true,Nat.mul_one]
      omega
    · have r0 : r x = 0 := by omega
      simp [pp,S,r0]
  change total v r ≤ total v pp at half
  change 30 * total v d + 116 * total v r ≤ _
  omega
end K23.Paths
