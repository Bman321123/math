import K23
import K23Trace

/-! Exact energy of a balanced colouring. All ordered pairs exclude the diagonal. -/
namespace K23.Trace
variable {n t : Nat}

theorem row_sum (f : Fin n → Fin n → Colour) (hf : Balanced n t f)
    (i : Colour) (x : Fin n) : total (List.finRange n) (edge f i x) = t := by
  have h := diagonal f hf.2 x i i
  rw [if_pos rfl] at h
  rw [←h]
  unfold raw
  congr 1
  funext z
  unfold edge
  split <;> simp

theorem raw_row_sum (f : Fin n → Fin n → Colour) (hf : Balanced n t f)
    (i : Colour) (x : Fin n) :
    total (List.finRange n) (fun y => raw (List.finRange n) (edge f) x y i i) =
      (t:Int)*t := by
  have col (z : Fin n) : total (List.finRange n) (fun y => edge f i y z) = t := by
    rw [←row_sum f hf i z]
    congr 1
    funext y
    unfold edge
    rw [hf.1 y z]
    simp [ne_comm]
  unfold raw
  rw [swap]
  simp only [←lmul, col]
  rw [←mul, row_sum f hf]

theorem off_add (a b : Fin n → Fin n → Int) :
    off (fun x y => a x y + b x y) = off a + off b := by
  simp only [off_sum,pairs,add]
  omega

theorem off_sub (a b : Fin n → Fin n → Int) :
    off (fun x y => a x y - b x y) = off a - off b := by
  simp only [off_sum,pairs,sub]
  omega

theorem off_scale (c : Int) (a : Fin n → Fin n → Int) :
    off (fun x y => c * a x y) = c * off a := by
  simp only [off_sum,pairs,←lmul,Int.mul_sub]

theorem off_const (n : Nat) (c : Int) :
    off (fun (_ _ : Fin n) => c) = (n:Int)*(n*c)-n*c := by
  simp only [off_sum,pairs,constant,List.length_finRange]

theorem first_moment (f : Fin n → Fin n → Colour) (hf : Balanced n t f) :
    off (fun x y => tr (comparison f x y)) =
    (n:Int)*(6*((t:Int)*t)+n)-n*(6*t+1) := by
  have tr_eq (x y : Fin n) : tr (comparison f x y) =
      total palette (fun i => raw (List.finRange n) (edge f) x y i i) + 1 := by
    unfold tr comparison augmented
    simp only [and_self]
    rw [add, show (total palette fun i => if f x y=i then 1 else 0) = 1 from delta (f x y) (fun _ => 1)]
  have row (x : Fin n) : total (List.finRange n) (fun y => tr (comparison f x y)) =
      6*((t:Int)*t)+n := by
    simp only [tr_eq, add]
    rw [swap]
    simp only [raw_row_sum f hf, constant, palette, List.length_finRange]
    simp
  have diag (x : Fin n) : tr (comparison f x x) = 6*(t:Int)+1 := by
    simp only [tr_eq, diagonal f hf.2, if_true, constant, palette, List.length_finRange]
    simp
  rw [off_sum]
  simp only [pairs,row,diag,constant,List.length_finRange]

def energy (f : Fin 37 → Fin 37 → Colour) (x y : Fin 37) : Int :=
  let M := comparison f x y
  4500000 + 100000*(gain M - 2*(tr M - M (f x y) (f x y))) + 3793000*(6-tr M)

theorem energy_sum (f : Fin 37 → Fin 37 → Colour) (hf : Balanced 37 6 f) :
    off (energy f) = 37*36*1500000 := by
  unfold energy
  rw [off_add, off_add, off_scale, off_scale, off_sub, off_sub, off_scale,
      augmented_trace f hf.1 hf.2, first_moment f hf, off_const, off_const]
  omega
end K23.Trace
