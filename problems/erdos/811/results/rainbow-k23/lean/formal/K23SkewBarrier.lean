import K23ComparisonCost

namespace K23.Trace

def anti (M : Matrix) : Matrix := fun i j => M i j - M j i
def symPart (M : Matrix) : Matrix := fun i j => M i j + M j i

theorem norm_parts (M : Matrix) : norm (symPart M) + norm (anti M) = 4*norm M := by
  have point (a b : Int) :
      (a+b)*(a+b)+(a-b)*(a-b) = (a*a+a*a)+(b*b+b*b) := by
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
    omega
  have sw : pairs palette (fun i j => M j i*M j i) = norm M :=
    swap palette palette (fun i j => M j i*M j i)
  simp only [norm,symPart,anti,pairs] at sw ⊢
  simp only [←add,point]
  simp only [add,sw]
  omega

theorem skew_barrier (M : Matrix) (R : Wedge.Container) (T : Int) (hr : R ∈ Wedge.containers)
    (row : ∀ i, total palette (M i) = T)
    (col : ∀ j, total palette (fun i => M i j) = T)
    (supp : ∀ i j, ¬R i j → M i j = 0) :
    25000 * norm (anti M) ≤ variation M T := by
  have r (i : Colour) : total palette (symPart M i) = T+T := by
    change total palette (fun j => M i j + M j i) = _
    rw [add,row,col]
  have c (j : Colour) : total palette (fun i => symPart M i j) = T+T := by
    simp only [symPart,add,row,col]
  have s (i j : Colour) (h : ¬R i j) : symPart M i j = 0 := by
    have h' : ¬R j i := by rwa [←(Wedge.properties hr i j).2]
    simp [symPart,supp i j h,supp j i h']
  have g := norm_barrier _ _ _ hr r c s
  have e : tr (symPart M) - 2*(T+T) = (tr M-2*T)+(tr M-2*T) := by
    simp only [tr,symPart,add]
    omega
  rw [e] at g
  simp only [Int.add_mul,Int.mul_add] at g
  have := norm_parts M
  unfold variation
  omega

theorem comparison_skew {n t : Nat} (f : Fin n → Fin n → Colour)
    (hf : Balanced n t f) (avoid : ¬Rainbow f) {x y : Fin n} (xy : x ≠ y) :
    25000*norm (anti (comparison f x y)) ≤ variation (comparison f x y) t := by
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
  exact skew_barrier M R t hR row col sup

end K23.Trace
