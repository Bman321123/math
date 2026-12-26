import K23Triangle

namespace K23.Triangle
open Cut Trace

def sideWeight (s : Mask) (b : Bool) (i : Colour) : Int :=
  if side s i = b then 1 else 0

private theorem commonTest : (sides.all fun s =>
    (prune (allowed s s s) [s]).all fun ts =>
      [true,false].any fun b =>
        total palette (sideWeight s b) == 3 &&
        ts.all (fun (a,c,d) => decide (sideWeight s b a ≤ agree a c d))) = true := by
  native_decide

theorem common {n t : Nat} (f : Fin n → Fin n → Colour) (hf : Balanced n t f)
    (avoid : ¬ Rainbow f) {x y z : Fin n} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {s} (hs : s ∈ sides) (tx : Twins f s x y) (tz : Twins f s z y) :
    3*t+1 ≤ agreement f x y + agreement f x z + agreement f y z := by
  let A := fun v : Cols => ∃ u, x ≠ u ∧ y ≠ u ∧ z ≠ u ∧ v = (f x u,f y u,f z u)
  have ex : ∀ v w, A v → A w → complementary v w = false := by
    rintro _ _ ⟨u,xu,yu,zu,rfl⟩ ⟨v,xv,yv,zv,rfl⟩
    exact noComplement f hf avoid x y z u v xy xz yz xu yu zu xv yv zv
  obtain ⟨ts,hmem,inc⟩ := preserve A ex [s] (allowed s s s) (by
    rintro _ ⟨u,xu,yu,zu,rfl⟩
    have a := tx u xu yu
    have b := (tz u zu yu).symm
    exact allow a (a.trans b) b)
  have q := List.all_eq_true.mp (List.all_eq_true.mp commonTest s hs) ts hmem
  obtain ⟨b,_,h⟩ := List.any_eq_true.mp q
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  apply triangle_sum (3*t) f hf x y z xy xz yz (sideWeight s b) (fun _ => 0) (fun _ => 0)
    1 (by decide)
  · intro u xu yu zu
    simp only [Int.add_zero,Int.one_mul]
    exact of_decide_eq_true (List.all_eq_true.mp h.2 (f x u,f y u,f z u)
      (inc _ ⟨u,xu,yu,zu,rfl⟩))
  · dsimp only
    rw [h.1,Trace.zero]
    have bound (i) : sideWeight s b i ≤ 1 := by unfold sideWeight; split <;> decide
    have pos : 0 ≤ agree (f x y) (f x z) (f y z) := by
      unfold agree
      repeat split <;> try decide
    have := bound (f x y)
    have := bound (f x z)
    omega

end K23.Triangle
