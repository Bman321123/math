import Std

/-! Trace count and augmentation for the comparison matrix.
    Matrices here are counts, without division by the colour degree. -/
namespace K23.Trace

variable {X Y : Type}

def total (s : List X) (f : X → Int) : Int := (s.map f).sum

theorem add (s : List X) (f g : X → Int) :
    total s (fun x => f x + g x) = total s f + total s g := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem zero (s : List X) : total s (fun _ => 0) = 0 := by
  induction s <;> simp_all [total]

theorem sub (s : List X) (f g : X → Int) :
    total s (fun x => f x - g x) = total s f - total s g := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem mul (s : List X) (f : X → Int) (r : Int) :
    total s f * r = total s (fun x => f x * r) := by
  induction s <;> simp_all [total, Int.add_mul]

theorem lmul (s : List X) (f : X → Int) (r : Int) :
    r * total s f = total s (fun x => r * f x) := by
  induction s <;> simp_all [total, Int.mul_add]

theorem swap (s : List X) (t : List Y) (f : X → Y → Int) :
    total s (fun x => total t (f x)) = total t (fun y => total s (fun x => f x y)) := by
  induction s with
  | nil => exact (zero t).symm
  | cons x xs ih =>
    change total t (f x) + total xs _ =
      total t (fun y => f x y + total xs (fun z => f z y))
    rw [ih, add]

def pairs (s : List X) (f : X → X → Int) :=
  total s (fun x => total s (f x))

theorem transpose (s : List X) (t : List Y) (f : X → X → Y → Y → Int) :
    pairs s (fun i j => pairs t (f i j)) =
    pairs t (fun x y => pairs s (fun i j => f i j x y)) := by
  unfold pairs
  simp only [swap s t]

theorem productTotal (s : List X) (f g : X → Int) :
    total s f * total s g = pairs s (fun i j => f i * g j) := by
  rw [mul]
  simp only [pairs, lmul]

def raw (s : List X) (A : Y → X → X → Int) (x y : X) (i j : Y) :=
  total s (fun z => A i x z * A j y z)

theorem trace_identity (s : List X) (t : List Y) (A : Y → X → X → Int)
    (sym : ∀ i x y, A i x y = A i y x) :
    pairs s (fun x y =>
      let a := total t (fun i => raw s A x y i i)
      a*a) =
    pairs s (fun x y => pairs t (fun i j =>
      raw s A x y i j * raw s A x y i j)) := by
  simp only [productTotal t]
  rw [transpose s t, transpose s t]
  congr 1
  funext i j
  simp only [raw, productTotal]
  change pairs s (fun x y => pairs s (fun z w => _)) = _
  rw [transpose s s]
  congr 1
  funext z w
  dsimp only
  congr 1
  funext x y
  rw [sym i x z, sym i y z, sym j x w, sym j y w]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

abbrev Col := Fin 6
def palette := List.finRange 6
def edge {n : Nat} (f : Fin n → Fin n → Col) (i : Col) (x z : Fin n) : Int :=
  if z != x && f x z == i then 1 else 0

theorem delta {n : Nat} (x : Fin n) (f : Fin n → Int) :
    total (List.finRange n) (fun y => if x=y then f y else 0) = f x := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    cases x using Fin.cases with
    | zero =>
      have h : ∀ x : Fin n, (0 : Fin (n+1)) ≠ x.succ := by intro x eq; have u := congrArg Fin.val eq; simp at u
      simp [total,List.finRange_succ,List.map_map,Function.comp_def,h]
      rw [show (List.map (fun _ => (0 : Int)) (List.finRange n)).sum = 0 from zero _]; omega
    | succ i =>
      have h : i.succ ≠ 0 := by intro eq; have u := congrArg Fin.val eq; simp at u
      simpa [total,List.finRange_succ,List.map_map,Function.comp_def,h] using ih i (fun k => f k.succ)

theorem diagonal {n t : Nat} (f : Fin n → Fin n → Col)
    (bal : ∀ p i, ((List.finRange n).filter fun q => q != p && f p q == i).length = t)
    (p : Fin n) (i j : Col) :
    raw (List.finRange n) (edge f) p p i j = if i=j then (t : Int) else 0 := by
  unfold raw
  by_cases h : i=j
  · subst j
    rw [if_pos rfl, ←bal p i]
    generalize List.finRange n = s
    induction s with
    | nil => rfl
    | cons z zs ih =>
      simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      by_cases cond : (z != p && f p z == i) = true
      · simp [edge,List.filter_cons,cond] at *
        omega
      · simp [edge,List.filter_cons,cond] at *
        omega
  · rw [if_neg h, ←zero (List.finRange n)]
    congr 1
    funext z
    simp [edge]
    split <;> split <;> simp_all

abbrev Matrix := Col → Col → Int
def tr (M : Matrix) := total palette fun i => M i i
def norm (M : Matrix) := pairs palette fun i j => M i j * M i j
def gain (M : Matrix) := tr M * tr M - norm M
def augmented (M : Matrix) (c : Col) : Matrix :=
  fun i j => M i j + if c=i ∧ c=j then 1 else 0

theorem augment (M : Matrix) (c : Col) :
    gain (augmented M c) - 2*(tr (augmented M c) - augmented M c c c) = gain M := by
  have h : tr (augmented M c) = tr M + 1 := by
    unfold tr augmented
    simp only [and_self]
    rw [add, show (total palette fun i => if c=i then 1 else 0) = 1 from delta c (fun _ => 1)]
  have h2 : norm (augmented M c) = norm M + (2*M c c + 1) := by
    have localEq (i j : Col) : augmented M c i j * augmented M c i j =
        M i j * M i j + (if c=i then if c=j then 2*M i j+1 else 0 else 0) := by
      unfold augmented
      by_cases a : c=i
      · subst i
        by_cases b : c=j <;> simp [b,Int.mul_add,Int.add_mul] <;> omega
      · simp [a]
    unfold norm pairs
    simp only [localEq,add]
    congr 1
    rw [←delta c (fun i => 2*M i i + 1)]
    congr 1
    funext i
    by_cases a : c=i
    · simp only [if_pos a]
      exact (delta c (fun j => 2*M i j + 1)).trans (by rw [a])
    · simp only [if_neg a, zero]
  unfold gain
  rw [h,h2]
  simp [augmented,Int.mul_add,Int.add_mul]
  omega

theorem selfGain {n t : Nat} (f : Fin n → Fin n → Col)
    (bal : ∀ p i, ((List.finRange n).filter fun q => q != p && f p q == i).length = t)
    (p : Fin n) : gain (raw (List.finRange n) (edge f) p p) = 30*(t:Int)*t := by
  unfold gain tr norm pairs
  simp only [diagonal f bal, if_true]
  have d (i : Col) :
      total palette (fun j => (if i=j then (t:Int) else 0) * (if i=j then (t:Int) else 0)) =
        (t:Int)*t := by
    rw [←delta i (fun _ => (t:Int)*t)]
    congr 1
    funext j
    split <;> simp
  simp only [d]
  have h (u : Int) : total palette (fun _ => u) = u+(u+(u+(u+(u+(u+0))))) := rfl
  rw [h,h]
  simp [Int.mul_add,Int.add_mul,Int.mul_assoc]
  omega
def off {n : Nat} (g : Fin n → Fin n → Int) : Int :=
  pairs (List.finRange n) fun x y => if x=y then 0 else g x y

theorem off_sum {n : Nat} (g : Fin n → Fin n → Int) :
    off g = pairs (List.finRange n) g - total (List.finRange n) (fun x => g x x) := by
  unfold off pairs
  rw [←sub]
  congr 1
  funext x
  rw [←delta x (g x), ←sub]
  congr 1
  funext y
  dsimp only
  split <;> omega

theorem constant (s : List X) (v : Int) :
    total s (fun _ => v) = (s.length : Int)*v := by
  induction s <;> simp_all [total, Int.add_mul, Int.add_comm]

def comparison {n : Nat} (f : Fin n → Fin n → Col) (x y : Fin n) :=
  augmented (raw (List.finRange n) (edge f) x y) (f x y)

/-- Exact integer form of the augmented trace identity. -/
theorem augmented_trace {n t : Nat} (f : Fin n → Fin n → Col)
    (sym : ∀ p q, f p q = f q p)
    (bal : ∀ p i, ((List.finRange n).filter fun q => q != p && f p q == i).length = t) :
    off (fun x y => gain (comparison f x y)) =
    2 * off (fun x y => tr (comparison f x y) - comparison f x y (f x y) (f x y))
      - n*(30*(t:Int)*t) := by
  have es : ∀ i x y, edge f i x y = edge f i y x := by
    intro i x y
    unfold edge
    rw [sym x y]
    simp [ne_comm]
  have allGain : pairs (List.finRange n) (fun x y =>
      gain (raw (List.finRange n) (edge f) x y)) = 0 := by
    have h := trace_identity (List.finRange n) palette (edge f) es
    unfold gain tr norm pairs
    simp only [sub]
    unfold pairs at h
    exact Int.sub_eq_zero_of_eq h
  have eq (x y : Fin n) : gain (comparison f x y) =
      gain (raw (List.finRange n) (edge f) x y) +
      2*(tr (comparison f x y) - comparison f x y (f x y) (f x y)) := by
    unfold comparison
    have h := augment (raw (List.finRange n) (edge f) x y) (f x y)
    omega
  rw [off_sum, off_sum]
  simp only [eq, selfGain f bal, constant, List.length_finRange]
  unfold pairs at allGain ⊢
  simp only [add, ←lmul, allGain]
  rw [constant,List.length_finRange,Int.mul_left_comm (30*(t:Int))]
  omega
end K23.Trace
