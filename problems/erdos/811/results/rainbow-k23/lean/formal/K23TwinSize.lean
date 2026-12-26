import K23BinarySplits

namespace K23.BinarySplits
open Cut K23.Paths
variable {t : Nat}

abbrev vertices (t : Nat) := List.finRange (6*t+1)

def twinGraph (f : Colouring t) (s : Triangle.Mask) (x y : V t) : Bool :=
  decide (∀ z : V t, x ≠ z → y ≠ z → binary f s x z = binary f s y z)

private theorem constSum {α : Type} (v : List α) (k : Nat) :
    total v (fun _ => k) = v.length*k := by
  induction v <;> simp_all [total,Nat.add_mul,Nat.add_comm]

private theorem nat_delta {n : Nat} (x : Fin n) :
    total (List.finRange n) (fun z => if x=z then 1 else 0) = 1 := by
  have h := Trace.delta x (fun _ => 1)
  have cast (v : List (Fin n)) (p : Fin n → Nat) :
      (total v p : Int) = Trace.total v (fun x => ↑(p x)) := by
    induction v <;> simp_all [total,Trace.total]
  apply Int.ofNat_inj.mp
  rw [cast]
  have eq (z : Fin n) : Int.ofNat (if x=z then 1 else 0) = if x=z then 1 else 0 := by split <;> rfl
  change Trace.total (List.finRange n) (fun z => Int.ofNat (if x=z then 1 else 0)) = 1
  exact (congrArg (Trace.total (List.finRange n)) (funext eq)).trans h

private def sideGraph (B : V t → V t → Bool) (b : Bool) (x y : V t) :=
  decide (x ≠ y ∧ B x y = b)

private theorem sideSize {B : V t → V t → Bool} (diag : ∀ x, B x x = false)
    (reg : ∀ x, degree (vertices t) B x = 3*t) (x : V t) (b : Bool) :
    degree (vertices t) (sideGraph B b) x = 3*t := by
  have h : degree (vertices t) (sideGraph B true) x = 3*t := by
    have eq : sideGraph B true x = B x := by
      funext w
      by_cases e : x=w
      · simp [sideGraph,e,diag]
      · simp [sideGraph,e]
    unfold degree
    rw [eq]
    exact reg x
  cases b with
  | true => exact h
  | false =>
    have pair : degree (vertices t) (sideGraph B false) x + degree (vertices t) (sideGraph B true) x +
        total (vertices t) (fun w => if x=w then 1 else 0) = 6*t+1 := by
      unfold degree
      rw [←add,←add]
      have eq : (fun w => (if sideGraph B false x w then 1 else 0) +
          (if sideGraph B true x w then 1 else 0) + if x=w then 1 else 0) = fun _ => 1 := by
        funext w
        by_cases e : x=w <;> cases a : B x w <;> simp [sideGraph,e,a]
      rw [eq,constSum,List.length_finRange,Nat.mul_one]
    rw [nat_delta,h] at pair
    omega

def disagree (B : V t → V t → Bool) (x y : V t) :=
  total (vertices t) (fun z => if x ≠ z ∧ y ≠ z ∧ B x z ≠ B y z then 1 else 0)

private theorem budget {B : V t → V t → Bool} (sym : ∀ x y, B x y = B y x)
    (diag : ∀ x, B x x = false) (reg : ∀ x, degree (vertices t) B x = 3*t)
    (x : V t) : total (vertices t) (disagree B x) = (3*t)*(6*t) := by
  have col (w : V t) : total (vertices t) (fun y =>
      if x ≠ w ∧ y ≠ w ∧ B x w ≠ B y w then 1 else 0) =
      (3*t)*(if x=w then 0 else 1) := by
    by_cases e : x=w
    · subst w; simp [constSum]
    have eq (y : V t) : (if x ≠ w ∧ y ≠ w ∧ B x w ≠ B y w then 1 else 0) =
      if sideGraph B (!(B x w)) w y then 1 else 0 := by
      unfold sideGraph
      rw [sym y w]
      by_cases yz : w=y
      · subst y; simp
      · have zy := Ne.symm yz
        cases B x w <;> cases B w y <;> simp [e,yz,zy]
    simp only [eq, if_neg e, Nat.mul_one]
    exact sideSize diag reg w _
  unfold disagree
  rw [transpose]
  simp only [col,mul]
  have pair : total (vertices t) (fun w => if x=w then 0 else 1) +
      total (vertices t) (fun w => if x=w then 1 else 0) = 6*t+1 := by
    rw [←add]
    have e : (fun w : V t => (if x=w then 0 else 1) + if x=w then 1 else 0) = fun _ => 1 := by
      funext w; split <;> decide
    rw [e,constSum,List.length_finRange,Nat.mul_one]
  rw [nat_delta] at pair
  congr 1
  omega

theorem twin_size {f : Colouring t} (hf : Balanced (6*t+1) t f)
    (avoid : ¬Rainbow f) (ht : 0 < t) {s : Triangle.Mask} (hs : s ∈ Triangle.sides)
    (x : V t) :
    degree (vertices t) (twinGraph f s) x ≤ 1 + (3*t)/2 := by
  let B := binary f s
  have sym (x y : V t) : B x y = B y x := by
    simp only [B,binary,hf.1 x y,ne_comm (a:=x) (b:=y)]
  have d := budget sym (fun x => by simp [B,binary]) (regular hf hs) x
  have point (y : V t) : disagree B x y+(4*t)*(if twinGraph f s x y then 1 else 0) ≤ 4*t := by
    by_cases h : twinGraph f s x y
    · have no (z : V t) : ¬(x ≠ z ∧ y ≠ z ∧ B x z ≠ B y z) := by
        rintro ⟨xz,yz,diff⟩
        exact diff (of_decide_eq_true h z xz yz)
      simp [disagree,no,constSum,h]
    · have xy : x ≠ y := by
        intro e
        subst y
        have a : twinGraph f s x x := by simp [twinGraph]
        exact h a
      simp only [h,if_false,Nat.mul_zero,Nat.add_zero]
      exact crossings hf avoid hs x y xy
  have b := mono (vertices t) (fun y _ => point y)
  rw [add,mul,constSum,List.length_finRange,d] at b
  let k := degree (vertices t) (twinGraph f s) x
  change (3*t)*(6*t)+(4*t)*k ≤ (6*t+1)*(4*t) at b
  have b' : t*(18*t+4*k) ≤ t*(24*t+4) := by
    rw [show t*(18*t+4*k) = (3*t)*(6*t)+(4*t)*k by
      rw [Nat.mul_add,show t*(18*t)=(3*t)*(6*t) by
        calc
          _ = (3*6)*(t*t) := by
            rw [show (18 : Nat) = 3*6 from rfl]; ac_rfl
          _ = _ := by ac_rfl
      ]; ac_rfl]
    rw [show t*(24*t+4)=(6*t+1)*(4*t) by
      rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_comm t 4]
      have a : t*(24*t)=(6*t)*(4*t) := by
        change t*((6*4)*t) = _
        ac_rfl
      rw [a]]
    exact b
  have lo := Nat.le_of_mul_le_mul_left b' ht
  change k ≤ 1+3*t/2
  omega

end K23.BinarySplits
