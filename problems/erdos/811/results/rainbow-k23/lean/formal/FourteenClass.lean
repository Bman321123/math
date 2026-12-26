import K23Paths

/-! The binary twin class bound for degree fourteen, using the disagreement
budget and a per-column estimate on the internal side of a class. -/
namespace K23.TwinsFourteen
open K23.Paths

abbrev V := Fin 85
abbrev Graph := V → V → Bool
abbrev vertices := List.finRange 85

def side (B : Graph) (b : Bool) (x y : V) :=
  decide (x ≠ y ∧ B x y = b)

def diff (B : Graph) (x y w : V) :=
  decide (x ≠ w ∧ y ≠ w ∧ B x w ≠ B y w)

def disagreements (B : Graph) (x y : V) :=
  total vertices (fun w => if diff B x y w then 1 else 0)

def twin (B : Graph) (x y : V) := decide (disagreements B x y = 0)

theorem twin_iff {B : Graph} {x y : V} :
    twin B x y ↔ ∀ w, x ≠ w → y ≠ w → B x w = B y w := by
  simp only [twin, decide_eq_true_eq]
  constructor
  · intro h w xw yw
    apply Classical.byContradiction; intro ne
    have mem : ∀ z : V, z ∈ vertices := by native_decide
    have pos : 0 < degree vertices (diff B x) y :=
      positive (y := w) (mem w)
        (by simp [diff,xw,yw,ne])
    exact Nat.ne_of_gt pos h
  · intro h
    have no (z : V) : diff B x y z = false := by
      simp only [diff, decide_eq_false_iff_not]
      exact fun ⟨xz,yz,ne⟩ => ne (h z xz yz)
    unfold disagreements
    simp only [no]
    native_decide

private theorem constSum (a : Nat) : total vertices (fun _ => a) = a * 85 := by
  have ones : total vertices (fun _ => 1) = 85 := by decide
  simpa only [ones, Nat.mul_one] using (mul vertices a (fun _ => 1))

private theorem diagCount : ∀ x : V, total vertices (fun w => if x=w then 1 else 0) = 1 := by
  native_decide

private theorem sideSize {B : Graph} (diag : ∀ x, B x x = false)
    (regular : ∀ x, degree vertices B x = 42) (x : V) (b : Bool) :
    degree vertices (side B b) x = 42 := by
  have h : degree vertices (side B true) x = 42 := by
    have eq : side B true x = B x := by
      funext w
      by_cases e : x=w
      · simp [side,e,diag]
      · simp [side,e]
    unfold degree
    rw [eq]
    exact regular x
  cases b with
  | true => exact h
  | false =>
    have pair : degree vertices (side B false) x + degree vertices (side B true) x +
        total vertices (fun w => if x=w then 1 else 0) = 85 := by
      unfold degree
      rw [← add, ← add]
      have eq : (fun w => (if side B false x w then 1 else 0) +
          (if side B true x w then 1 else 0) + if x=w then 1 else 0) = fun _ => 1 := by
        funext w
        by_cases e : x=w <;> cases t : B x w <;> simp [side,e,t]
      rw [eq,constSum]
    rw [diagCount] at pair
    omega


private theorem budget {B : Graph} (sym : ∀ x y, B x y = B y x)
    (diag : ∀ x, B x x = false) (regular : ∀ x, degree vertices B x = 42)
    (x : V) : total vertices (disagreements B x) = 3528 := by
  have col (w : V) : total vertices (fun y => if diff B x y w then 1 else 0) =
      42*(if x=w then 0 else 1) := by
    by_cases e : x=w
    · subst w; simp only [diff, ne_eq, not_true_eq_false, false_and, decide_false]
      native_decide
    have eq (y : V) : diff B x y w = side B (!(B x w)) w y := by
      unfold side diff
      rw [sym y w]
      by_cases t : w=y
      · subst y; simp
      · have t' := Ne.symm t
        cases B x w <;> cases B w y <;> simp [e,t,t']
    simp only [eq, if_neg e, Nat.mul_one]
    exact sideSize diag regular w _
  unfold disagreements
  rw [transpose vertices vertices (fun y w => if diff B x y w then 1 else 0)]
  simp only [col, mul]
  have off : ∀ z : V, total vertices (fun w => if z=w then 0 else 1) = 84 := by native_decide
  rw [off]

private theorem internalSide {B : Graph} (sym : ∀ x y, B x y = B y x) (x : V) :
    ∃ b, ∀ w, x ≠ w → twin B x w → B x w = b := by
  by_cases h : ∃ w, x ≠ w ∧ twin B x w
  · obtain ⟨u,xu,tu⟩ := h
    refine ⟨B x u, ?_⟩
    intro w xw tw
    by_cases e : w=u
    · rw [e]
    rw [twin_iff.mp tu w xw (Ne.symm e), sym u w, ← twin_iff.mp tw u xu e]
  · exact ⟨false,fun w xw tw => False.elim (h ⟨w,xw,tw⟩)⟩


-- At a nontwin partner on the internal side, the two rows agree
-- on all other members of the class. The extra unit covers column x.
private theorem internalBound {B : Graph} (sym : ∀ x y, B x y = B y x)
    (diag : ∀ x, B x x = false) (regular : ∀ x, degree vertices B x = 42)
    {x y : V} {b : Bool} (ib : ∀ w, x ≠ w → twin B x w → B x w = b)
    (adj : side B b x y) (nt : ¬twin B x y) :
    disagreements B x y + 2*degree vertices (twin B) x ≤ 84 := by
  obtain ⟨xy,col⟩ := of_decide_eq_true adj
  have estimate (w : V) :
      (if diff B x y w then 1 else 0) + 2*(if twin B x w then 1 else 0) + (if y=w then 1 else 0) ≤
      (if side B b x w then 1 else 0) + (if side B b y w then 1 else 0) +
      if x=w then 1 else 0 := by
    by_cases xw : x=w
    · subst w
      have sy : side B b y x := by simp [side,Ne.symm xy,sym y x,col]
      simp [sy,diff,Ne.symm xy]
      split <;> omega
    by_cases yw : y=w
    · subst w; simp [nt,diff,adj,Ne.symm xy] <;> omega
    by_cases tw : twin B x w
    · have s : B y w = b := by rw [sym, ← twin_iff.mp tw y xy (Ne.symm yw),col]
      simp [side,diff,xw,yw,s,tw,ib w xw tw]
    · simp only [if_neg tw,Nat.mul_zero,Nat.add_zero]
      unfold diff side
      cases B x w <;> cases B y w <;> cases b <;> simp [xw,yw]
  have h := mono vertices (fun w _ => estimate w)
  rw [add,add,mul,add,add,diagCount,diagCount] at h
  change disagreements B x y + 2*degree vertices (twin B) x + 1 ≤ degree vertices (side B b) x + degree vertices (side B b) y + 1 at h
  rw [sideSize diag regular,sideSize diag regular] at h
  omega

theorem class_bound (B : Graph) (sym : ∀ x y, B x y = B y x)
    (diag : ∀ x, B x x = false) (regular : ∀ x, degree vertices B x = 42)
    (bound : ∀ x y, x ≠ y → disagreements B x y ≤ 56) (x : V) :
    degree vertices (twin B) x ≤ 18 := by
  apply Classical.byContradiction
  intro large
  obtain ⟨b,ib⟩ := internalSide sym x
  have point (y : V) : disagreements B x y + 46*(if twin B x y then 1 else 0) +
      10*(if side B b x y then 1 else 0) ≤ 56 := by
    by_cases h : twin B x y
    · rw [if_pos h,show disagreements B x y = 0 from of_decide_eq_true h]
      split <;> decide
    rw [if_neg h]
    by_cases a : side B b x y
    · have := internalBound sym diag regular ib a h
      rw [if_pos a]; omega
    · have ne : x ≠ y := by
        intro eq
        apply h
        rw [twin_iff,eq]
        exact fun _ _ _ => rfl
      rw [if_neg a]
      simpa using bound x y ne
  have h := mono vertices (fun y _ => point y)
  rw [add,add,mul,mul,constSum,budget sym diag regular] at h
  change 3528 + 46*degree vertices (twin B) x + 10*degree vertices (side B b) x ≤ _ at h
  rw [sideSize diag regular] at h
  omega

end K23.TwinsFourteen
