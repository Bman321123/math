import K23Paths

/-! Counting marked edges on 37 vertices. Degrees and edge counts are ordered. -/
namespace K23.Paths

variable {α : Type}
private theorem constSum (v : List α) (k : Nat) :
    total v (fun _ => k) = v.length*k := by
  induction v <;> simp_all [total,Nat.add_mul,Nat.add_comm]

/-- A graph with disjoint neighbourhoods at the ends of each edge
    has at most half of all ordered pairs among its nonisolated vertices. -/
theorem restrictedMantel (v : List α) (E : α → α → Bool) (U : α → Nat)
    (sym : ∀ x y, E x y = E y x)
    (adj : ∀ x y, E x y → 1 ≤ U x)
    (free : ∀ x y z, E x y → E x z → E y z → False) :
    2 * total v (degree v E) ≤ total v U * total v U := by
  let d := degree v E
  let n := total v U
  have pair (x y : α) (h : E x y) : d x + d y ≤ n := by
    unfold d degree n
    rw [← add]
    apply mono
    intro z _
    by_cases xz : E x z
    · have yz : ¬E y z := free x y z h xz
      simpa [xz,yz] using adj z x ((sym x z) ▸ xz)
    by_cases yz : E y z
    · simpa [xz,yz] using adj z y ((sym y z) ▸ yz)
    simp [xz,yz]
  have single (x : α) : d x ≤ n * U x := by
    by_cases has : ∃ y, E x y
    · obtain ⟨y,h⟩ := has
      exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (pair x y h))
        (Nat.le_mul_of_pos_right _ (adj x y h))
    have zero : d x ≤ total v (fun _ => 0) := by
      apply mono
      intro y _
      simp [show ¬ E x y from fun h => has ⟨y,h⟩]
    rw [constSum,Nat.mul_zero] at zero
    omega
  let p := fun x => n * U x - d x
  have step := capacity (v:=v) E sym p (by
    intro x y _ _ h
    exact Nat.le_sub_of_add_le (by
      rw [Nat.add_comm]
      exact Nat.le_trans (pair x y h) (Nat.le_mul_of_pos_right _ (adj x y h))))
  have bound : total v p + total v d ≤ n * total v U := by
    rw [← add, ← mul]
    apply mono
    intro x _
    unfold p
    have := single x
    omega
  change total v d ≤ total v p at step
  change 2 * total v d ≤ n * total v U
  omega

theorem markedGraph (v : List α) (size : v.length = 37)
    (E M : α → α → Bool)
    (sym : ∀ x y, E x y = E y x) (ms : ∀ x y, M x y = M y x)
    (sub : ∀ x y, M x y → E x y)
    (free : ∀ x y z, E x y → E x z → E y z → False)
    (localCap : ∀ x y, M x y → degree v E x + degree v E y ≤ 8) :
    8 * total v (degree v E) + 29 * total v (degree v M) ≤ 4 * 37^2 := by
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
  have part : total v U + total v S = 37 := by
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
  have small (x : α) (hx : x ∈ v) : a x ≤ 8 * S x := by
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
  let p := fun x => 8 * S x - a x
  have upper := capacity (v:=v) M ms p (by
    intro x y _ hy h
    have hr : 0 < r x := positive hy h
    have l := le y
    have b : d x + d y ≤ 8 := localCap x y h
    unfold p
    rw [act]
    simp only [S,hr,if_true]
    change r y ≤ 8 * 1 - d x
    omega)
  have joint : total v p + total v a ≤ 8 * total v S := by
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
  have limit : total v U * total v U ≤ 37 * total v U :=
    Nat.mul_le_mul_right _ (by omega)
  change total v r ≤ total v p at upper
  change 8 * total v d + 29 * total v r ≤ _
  omega
end K23.Paths
