import K23Common

namespace K23.Triangle
open Cut

def goodShape (p q r : Mask) :=
  p != q && p != r && q != r &&
  Trace.palette.any (fun i => Trace.palette.any (fun j => decide (i ≠ j ∧ side p i = side p j ∧ side q i = side q j ∧ side r i = side r j)))

private def labelled := sides.flatMap fun p => sides.flatMap fun q => sides.flatMap fun r =>
  let t := allowed p q r
  (prune t sides).map fun v => (goodShape p q r,(v,t))

private def rejectsShape (d : Branch) (w : Six.Row) : Bool :=
  let s := w[0]!
  decide (0 < s ∧ 3*s ≤ mass w) &&
    d.1.all (fun (a,b,c) => X w a + Y w b + Z w c ≤ s*agree a b c) &&
    d.2.all (fun (c,b,a) => lost w a b c + 3*s < 2*mass w+s*(3+agree a b c))

private def shapeRows : List (Bool × Branch) → List Six.Row → Bool
  | [], [] => true
  | (g,d)::ds, w::ws => (g || rejectsShape d w) && shapeRows ds ws
  | _, _ => false

private theorem shapeCheck : shapeRows labelled pool = true := by native_decide

private theorem shapeRow {ds : List (Bool × Branch)} {ws : List Six.Row}
    (h : shapeRows ds ws = true) {d} (hd : (false,d) ∈ ds) : ∃ w, rejectsShape d w = true := by
  induction ds generalizing ws with
  | nil => simp at hd
  | cons b bs ih =>
    cases ws with
    | nil => simp [shapeRows] at h
    | cons w rest =>
      rw [shapeRows,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hd with rfl|hm
      · exact ⟨w,h.1⟩
      · exact ih h.2 hm

theorem low_triangle_shape {n t : Nat} (f : Fin n → Fin n → Colour)
    (hf : Balanced n t f) (ht : 2 ≤ t) (avoid : ¬ Rainbow f)
    (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (lx : agreement f x y < t) (ly : agreement f x z < t) (lz : agreement f y z < t)
    {p q r : Mask} (hp : p ∈ sides) (hq : q ∈ sides) (hr : r ∈ sides)
    (hxy : Twins f p x y) (hxz : Twins f q x z) (hyz : Twins f r y z) :
    goodShape p q r = true := by
  apply Classical.byContradiction
  intro h
  have ng : goodShape p q r = false := by
    cases e : goodShape p q r <;> simp_all
  let A := fun v : Cols => ∃ u, x ≠ u ∧ y ≠ u ∧ z ≠ u ∧ v = (f x u,f y u,f z u)
  have ex : ∀ v w, A v → A w → complementary v w = false := by
    rintro _ _ ⟨u,xu,yu,zu,rfl⟩ ⟨v,xv,yv,zv,rfl⟩
    exact noComplement f hf avoid x y z u v xy xz yz xu yu zu xv yv zv
  obtain ⟨ts,hm,inc⟩ := preserve A ex sides (allowed p q r) (by
    rintro _ ⟨u,xu,yu,zu,rfl⟩
    exact allow (hxy u xu yu) (hxz u xu zu) (hyz u yu zu))
  have hb : (false,(ts,allowed p q r)) ∈ labelled :=
    List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,List.mem_flatMap.mpr ⟨r,hr,
      List.mem_map.mpr ⟨ts,hm,by rw [ng]⟩⟩⟩⟩
  obtain ⟨w,hw⟩ := shapeRow shapeCheck hb
  simp only [rejectsShape,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨hs,hm⟩,ho⟩,hi⟩ := hw
  have impossible := triangle_sum (3*t-3) f hf x y z xy xz yz (X w) (Y w) (Z w) w[0]! hs (by
    intro u xu yu zu
    exact of_decide_eq_true (List.all_eq_true.mp ho (f x u,f y u,f z u)
      (inc _ ⟨u,xu,yu,zu,rfl⟩))) (by
    have h1 := hxz y xy yz.symm
    have h2 := hyz x xy.symm xz.symm
    rw [hf.1 z y] at h1
    rw [hf.1 y x, hf.1 z x] at h2
    have internal := allow (hxy z xz yz).symm h1.symm h2.symm
    have base := of_decide_eq_true (List.all_eq_true.mp hi (f y z,f x z,f x y) internal)
    have grow := Int.mul_le_mul_of_nonneg_left hm (show 0 ≤ (t:Int)-2 by omega)

    have cast : ((3*t-3 : Nat) : Int) = 3*(t:Int)-3 := by omega
    dsimp only at base ⊢
    rw [cast]

    change lost w (f x y) (f x z) (f y z) + _ < (t:Int)*mass w + _
    simp only [Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at grow base ⊢
    omega)
  change 3*t-3+1 ≤ agreement f x y + agreement f x z + agreement f y z at impossible
  omega

end K23.Triangle
