import K23TriangleData
import K23Bound

namespace K23.Triangle
open Cut
private theorem mem {n} (i : Fin n) : i ∈ List.finRange n := by
  simp [List.finRange,List.mem_ofFn]

private theorem normSide : ((List.finRange 64).all fun a =>
    card (side a) != 3 || sides.any fun b =>
      decide (∀ i j : Colour, side a i = side a j → side b i = side b j)) = true := by
  native_decide

variable {n t : Nat} (f : Fin n → Fin n → Colour)

theorem oriented (hf : Balanced n t f) (avoid : ¬ Rainbow f) {x y} (hne : x ≠ y)
    (low : sumSix (fun i => comparison f x y i i) < t) :
    ∃ a ∈ sides, Twins f a x y := by
  obtain ⟨a,ca,ha⟩ := lowMask f hf avoid hne low
  have h := List.all_eq_true.mp normSide a (mem a)
  simp only [ca, bne_self_eq_false, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨b,hb,eq⟩ := h
  exact ⟨b,hb,fun z xz yz => eq _ _ (ha z xz yz)⟩

theorem preserve (A : Cols → Prop)
    (ex : ∀ v w, A v → A w → complementary v w = false)
    (ss : List Mask) (ts : List Cols) (inc : ∀ v, A v → v ∈ ts) :
    ∃ us ∈ prune ts ss, ∀ v, A v → v ∈ us := by
  induction ss generalizing ts with
  | nil => exact ⟨ts,by simp [prune],inc⟩
  | cons s ss ih =>
    rw [prune]
    split
    · by_cases found : ∃ u, A u ∧ hits s u
      · obtain ⟨u,hu,hit⟩ := found
        obtain ⟨us,hs,h⟩ := ih (ts.filter fun v => !misses s v) (by
          intro v hv
          refine List.mem_filter.mpr ⟨inc v hv,?_⟩
          cases e : misses s v with
          | false => rfl
          | true =>
            have bad : complementary u v := by
              apply decide_eq_true
              intro i
              rw [of_decide_eq_true hit i,of_decide_eq_true e i]
              simp
            exact False.elim (Bool.noConfusion ((ex u v hu hv).symm.trans bad)))
        exact ⟨us,List.mem_append_right _ hs,h⟩
      · obtain ⟨us,hs,h⟩ := ih (ts.filter fun v => !hits s v) (by
          intro v hv
          refine List.mem_filter.mpr ⟨inc v hv,?_⟩
          cases e : hits s v
          · rfl
          · exact False.elim (found ⟨v,hv,e⟩))
        exact ⟨us,List.mem_append_left _ hs,h⟩
    · exact ih ts inc

private theorem accepted {ds : List Branch} {ws : List Six.Row}
    (h : verify ds ws = true) {d} (hd : d ∈ ds) : ∃ w, accepts d w = true := by
  induction ds generalizing ws with
  | nil => simp at hd
  | cons b bs ih =>
    cases ws with
    | nil => simp [verify] at h
    | cons w rest =>
      rw [verify, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hd with rfl | hm
      · exact ⟨w,h.1⟩
      · exact ih h.2 hm

theorem allow {p q r : Mask} {a b c : Colour}
    (h : side p a = side p b) (g : side q a = side q c) (l : side r b = side r c) :
    (a,b,c) ∈ allowed p q r := by
  refine List.mem_filter.mpr ⟨?_,by simp [h,g,l]⟩
  exact List.mem_flatMap.mpr ⟨a,mem a,List.mem_flatMap.mpr ⟨b,mem b,
    List.mem_map.mpr ⟨c,mem c,rfl⟩⟩⟩

private theorem extend (t : Nat) (ht : 2 ≤ t) (m s v k : Int)
    (massBound : 2*s ≤ m) (base : v+5*s < 2*m+s*k) :
    v+(2*(t:Int)+1)*s < (t:Int)*m+s*k := by
  have h := Int.mul_le_mul_of_nonneg_left massBound (show 0 ≤ (t:Int)-2 by omega)
  rw [Int.sub_mul, Int.sub_mul, Int.mul_comm (t:Int) (2*s), Int.mul_assoc] at h
  rw [Int.add_mul, Int.mul_comm (2*(t:Int)) s, Int.mul_left_comm]
  omega

def agreement (x y : Fin n) := sumSix (fun i => comparison f x y i i)

theorem low_triangle (hf : Balanced n t f) (ht : 2 ≤ t) (avoid : ¬ Rainbow f)
    (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (lx : agreement f x y < t) (ly : agreement f x z < t) (lz : agreement f y z < t) :
    2*t+2 ≤ agreement f x y + agreement f x z + agreement f y z := by
  obtain ⟨p,hp,hxy⟩ := oriented f hf avoid xy lx
  obtain ⟨q,hq,hxz⟩ := oriented f hf avoid xz ly
  obtain ⟨r,hr,hyz⟩ := oriented f hf avoid yz lz
  let A := fun v : Cols => ∃ u, x ≠ u ∧ y ≠ u ∧ z ≠ u ∧ v = (f x u,f y u,f z u)
  have ex : ∀ v w, A v → A w → complementary v w = false := by
    rintro _ _ ⟨u,xu,yu,zu,rfl⟩ ⟨v,xv,yv,zv,rfl⟩
    exact noComplement f hf avoid x y z u v xy xz yz xu yu zu xv yv zv
  obtain ⟨ts,hmem,inc⟩ := preserve A ex sides (allowed p q r) (by
    rintro _ ⟨u,xu,yu,zu,rfl⟩
    exact allow (hxy u xu yu) (hxz u xu zu) (hyz u yu zu))
  have hb : (ts,allowed p q r) ∈ cases3 :=
    List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,List.mem_flatMap.mpr ⟨r,hr,
      List.mem_map.mpr ⟨ts,hmem,rfl⟩⟩⟩⟩
  obtain ⟨w,hw⟩ := accepted certified hb
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨_,hs⟩,hm⟩,ho⟩,hi⟩ := hw
  apply triangle_sum (2*t+1) f hf x y z xy xz yz (X w) (Y w) (Z w) w[0]! hs
  · intro u xu yu zu
    exact of_decide_eq_true (List.all_eq_true.mp ho (f x u,f y u,f z u)
      (inc _ ⟨u,xu,yu,zu,rfl⟩))
  · have h1 := hxz y xy yz.symm
    have h2 := hyz x xy.symm xz.symm
    rw [hf.1 z y] at h1
    rw [hf.1 y x, hf.1 z x] at h2
    have internal := allow (hxy z xz yz).symm h1.symm h2.symm
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    exact extend t ht (mass w) w[0]! (lost w (f x y) (f x z) (f y z))
      (3+agree (f x y) (f x z) (f y z)) hm
      (of_decide_eq_true (List.all_eq_true.mp hi (f y z,f x z,f x y) internal))

theorem degreeSix {g : DegreeSix.Coloring} (hf : Balanced 37 6 g) (avoid : ¬ Rainbow g) :
    DegreeSix.Triangle g := by
  intro x y z xz xy zy h1 h2
  change agreement g x y ≤ 4 at h1
  change agreement g z y ≤ 4 at h2
  change 6 ≤ agreement g x z
  by_cases h : agreement g x z < 6
  · have a := low_triangle g hf (by decide) avoid x z y xz xy zy h (by omega) (by omega)
    omega
  omega
end K23.Triangle
