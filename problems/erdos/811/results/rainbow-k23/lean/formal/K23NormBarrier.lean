import K23WedgeSupport
import K23Energy
import K23Triangle

namespace K23.Trace
open Wedge (Container containers)

def inner (A B : Matrix) : Int := pairs palette (fun i j => A i j * B i j)
def identity : Matrix := fun i j => if i=j then 1 else 0

private theorem nonnegative_square (a : Int) : 0 ≤ a*a := by
  rcases Int.le_total 0 a with h|h
  · exact Int.mul_nonneg h h
  · have q := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    simpa only [Int.neg_mul_neg] using q

private theorem totalMono {α : Type} (v : List α) (a b : α → Int)
    (h : ∀ i, a i ≤ b i) : total v a ≤ total v b := by
  induction v with
  | nil => exact Int.le_refl _
  | cons i l ih => exact Int.add_le_add (h i) ih

theorem inner_sym (A B : Matrix) : inner A B = inner B A := by
  unfold inner
  simp only [Int.mul_comm]

theorem inner_scale (s : Int) (A B : Matrix) :
    inner (fun i j => s*A i j) B = s*inner A B := by
  simp only [inner,pairs,Int.mul_assoc,lmul]

theorem inner_sub (A B C : Matrix) :
    inner (fun i j => A i j - B i j) C = inner A C - inner B C := by
  simp only [inner,pairs,Int.sub_mul,sub]

theorem inner_trace (A : Matrix) : inner identity A = tr A := by
  unfold inner identity tr pairs
  congr 1
  funext i
  have eq (j : Colour) : (if i=j then 1 else 0) * A i j = if i=j then A i j else 0 := by
    split <;> simp
  simpa only [eq] using delta i (A i)

theorem inner_norm (A : Matrix) : inner A A = norm A := rfl

theorem inner_I : inner identity identity = 6 := by decide

private def potential (R : Container) (i : Colour) : Int :=
  let d := fun j => Cut.card (R j)
  if palette.any (fun j => d j == 2) then
    if d i == 2 then 60 else if d i == 6 then 0 else 20
  else if palette.any (fun j => d j == 6) then
    if d i == 6 then 0 else 45
  else if d i == 1 then 90 else if d i == 5 then 18 else 30

private def anchor (R : Container) : Matrix :=
  fun i j => if R i j then potential R i + potential R j else 0

private def projection (R : Container) : Matrix :=
  fun i j => 180*identity i j-anchor R i j

private theorem anchorData :
    containers.all (fun R => decide (total palette (potential R) = 180 ∧
      tr (anchor R) = 360 ∧ norm (projection R) ≤ 129600)) = true := by native_decide

private theorem anchorMass (M : Matrix) (R : Container) (t : Int)
    (row : ∀ i, total palette (M i) = t)
    (col : ∀ j, total palette (fun i => M i j) = t)
    (supp : ∀ i j, ¬R i j → M i j = 0) (hr : R ∈ containers) :
    inner (anchor R) M = 360*t := by
  have h := of_decide_eq_true (List.all_eq_true.mp anchorData R hr)
  have point (i j : Colour) : anchor R i j * M i j =
      potential R i * M i j + potential R j * M i j := by
    unfold anchor
    by_cases r : R i j
    · simp [r,Int.add_mul]
    · simp [r,supp i j r]
  have first : (total palette fun i => total palette fun j => potential R i * M i j) =
      t*total palette (potential R) := by
    have eq (i : Colour) : (total palette fun j => potential R i * M i j) =
        t * potential R i := by rw [←lmul,row,Int.mul_comm]
    simp only [eq,lmul]
  have second : (total palette fun i => total palette fun j => potential R j * M i j) =
      t*total palette (potential R) := by
    rw [swap]
    have eq (j : Colour) : (total palette fun i => potential R j * M i j) =
        t * potential R j := by rw [←lmul,col,Int.mul_comm]
    simp only [eq,lmul]
  simp only [inner,pairs,point,add,first,second,h.1]
  omega

private theorem squareEstimate (B A : Matrix) (D : Int)
    (cross : inner B A = 180*D) (bound : norm A ≤ 129600) :
    D*D ≤ 4*norm B := by
  have point (i j : Colour) :
      D*(D*(A i j*A i j)) + 518400*(B i j*B i j) ≥ 1440*(D*(B i j*A i j)) := by
    let b := B i j
    let a := A i j
    have h := nonnegative_square (720*b-D*a)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at h
    rw [show (720*b)*(720*b) = (720*720)*(b*b) by ac_rfl,
      show (720*b)*(D*a) = 720*(D*(b*a)) by ac_rfl,
      show (D*a)*(720*b) = 720*(D*(b*a)) by ac_rfl,
      show (D*a)*(D*a) = D*(D*(a*a)) by ac_rfl] at h
    exact (show D*(D*(a*a)) + 518400*(b*b) ≥ 1440*(D*(b*a)) by omega)
  have p := totalMono palette _ _ (fun i => totalMono palette _ _ (point i))
  simp only [←lmul,add] at p
  change 1440*(D*inner B A) ≤ D*(D*norm A) + 518400*norm B at p
  rw [cross,show D*(180*D) = 180*(D*D) by ac_rfl] at p
  have h := Int.mul_le_mul_of_nonneg_left bound (nonnegative_square D)
  rw [Int.mul_comm (D*D) 129600] at h
  rw [show 1440*(180*(D*D)) = 259200*(D*D) by rw [←Int.mul_assoc]; rfl] at p
  change 259200*(D*D) ≤ D*(D*norm A)+518400*norm B at p
  rw [show D*(D*norm A) = (D*D)*norm A by ac_rfl] at p
  omega

private theorem projected_norm (M : Matrix) (t : Int) :
    norm (fun i j => t*identity i j-M i j) =
      6*(t*t)-2*(t*tr M)+norm M := by
  let B := fun i j => t*identity i j-M i j
  change inner B B = _
  conv => lhs; arg 1; unfold B
  rw [inner_sub,inner_scale]
  have A : inner identity B = t*6-tr M := by
    unfold B
    rw [inner_sym,inner_sub,inner_scale,inner_I,inner_sym (A := M),inner_trace]
  have C : inner M B = t*tr M-norm M := by
    unfold B
    rw [inner_sym,inner_sub,inner_scale,inner_trace,inner_norm]
  rw [A,C,Int.mul_sub,show t*(t*6)=6*(t*t) by ac_rfl]
  omega

/-- The six-colour comparison norm bound in integer units. -/
theorem norm_barrier (M : Matrix) (R : Container) (t : Int) (hr : R ∈ containers)
    (row : ∀ i, total palette (M i) = t)
    (col : ∀ j, total palette (fun i => M i j) = t)
    (supp : ∀ i j, ¬R i j → M i j = 0) :
    8*(t*t) + (tr M-2*t)*(tr M-2*t) ≤ 4*norm M := by
  let D := 6*t-tr M
  let B := fun i j => t*identity i j-M i j
  let A := projection R
  have data := of_decide_eq_true (List.all_eq_true.mp anchorData R hr)
  have m := anchorMass M R t row col supp hr
  have eq : inner B A = 180*D := by
    unfold B A D projection
    rw [inner_sub,inner_scale]
    have d : inner identity (projection R) = 180*6-360 := by
      rw [inner_sym]
      unfold projection
      rw [inner_sub,inner_scale,inner_I,inner_sym (A := anchor R),inner_trace,data.2.1]
    have b : inner M (projection R) = 180*tr M-360*t := by
      rw [inner_sym]
      unfold projection
      rw [inner_sub,inner_scale,inner_trace,m]
    change t*inner identity (projection R) - inner M (projection R) = _
    rw [d,b,Int.mul_sub]
    omega
  have g := squareEstimate B A D eq data.2.2
  unfold B D at g
  rw [projected_norm] at g
  let K := tr M
  change (6*t-K)*(6*t-K) ≤ 4*(6*(t*t)-2*(t*K)+norm M) at g
  change 8*(t*t)+(K-2*t)*(K-2*t) ≤ 4*norm M
  simp only [Int.sub_mul,Int.mul_sub] at g ⊢
  rw [show (6*t)*(6*t)=36*(t*t) by ac_rfl,show (6*t)*K=6*(t*K) by ac_rfl,
    show K*(6*t)=6*(t*K) by ac_rfl] at g
  rw [show (2*t)*(2*t)=4*(t*t) by ac_rfl,show (2*t)*K=2*(t*K) by ac_rfl,
    show K*(2*t)=2*(t*K) by ac_rfl]
  omega

theorem trace_agreement {n : Nat} (f : Fin n → Fin n → Colour) (x y : Fin n) :
    tr (comparison f x y) = (Triangle.agreement f x y : Int) := by
  have cast (g : Colour → Nat) : total palette (fun i => (g i : Int)) = ↑(sumSix g) := by
    unfold palette total sumSix
    induction List.finRange 6 with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]
  simp only [tr,Triangle.agreement,DegreeSix.sameEntries,cast]

theorem comparison_norm {n t : Nat} (f : Fin n → Fin n → Colour)
    (hf : Balanced n t f) (avoid : ¬Rainbow f) {x y : Fin n} (xy : x ≠ y) :
    let T : Int := t
    let K := tr (comparison f x y)
    8*(T*T)+(K-2*T)*(K-2*T) ≤ 4*norm (comparison f x y) := by
  let M := comparison f x y
  obtain ⟨R,hR,allowed⟩ := Wedge.contained f hf avoid x y xy
  have cast (g : Colour → Nat) : total palette (fun i => (g i : Int)) = ↑(sumSix g) := by
    unfold palette total sumSix
    induction List.finRange 6 with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]
  have row (i : Colour) : total palette (M i) = t := by
    change total palette (fun j => comparison f x y i j) = t
    simp only [DegreeSix.sameEntries,cast,comparison_row f x y xy hf]
  have col (j : Colour) : total palette (fun i => M i j) = t := by
    simp only [M,DegreeSix.sameEntries,cast,comparison_col f x y xy hf]
  have sup (i j : Colour) (r : ¬R i j) : M i j = 0 := by
    have ne : i ≠ j := fun e => r (e ▸ (Wedge.properties hR i i).1)
    have z : ¬ 0 < K23.comparison f x y i j := by
      simp only [K23.comparison,ne,and_false,if_false,Nat.add_zero,rawCount_pos]
      rintro ⟨z,xz,yz,rfl,rfl⟩
      exact r (allowed z xz yz)
    simp [M,DegreeSix.sameEntries,show K23.comparison f x y i j = 0 by omega]
  exact norm_barrier M R t hR row col sup

theorem comparison_diag_le {n t : Nat} (f : Fin n → Fin n → Colour)
    (hf : Balanced n t f) {x y : Fin n} (xy : x ≠ y) :
    (comparison f x y (f x y) (f x y) ≤ (t:Int)) ∧
      comparison f x y (f x y) (f x y) ≤ tr (comparison f x y) := by
  let c := f x y
  have get (g : Colour → Nat) (s : List Colour) (mem : c ∈ s) :
      g c ≤ (s.map g).sum := by
    induction s with
    | nil => simp at mem
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp mem with rfl|h
      · omega
      · have := ih h; omega
  have all (i : Colour) : i ∈ palette := by revert i; decide
  have a := get (K23.comparison f x y c) palette (all c)
  have b := get (fun i => K23.comparison f x y i i) palette (all c)
  change K23.comparison f x y c c ≤ sumSix (K23.comparison f x y c) at a
  change K23.comparison f x y c c ≤ Triangle.agreement f x y at b
  rw [comparison_row f x y xy hf c] at a
  simp only [DegreeSix.sameEntries,trace_agreement]
  exact ⟨Int.ofNat_le.mpr a,Int.ofNat_le.mpr b⟩

end K23.Trace
