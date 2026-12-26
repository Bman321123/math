import K23Normalize
import K23WedgeSupport
import K23WedgeSum

namespace K23.Wedge
open Cut Triangle

def compatible (R : Container) := allCols.filter fun (a,b,c) =>
  side 7 a == side 7 b && side 25 a == side 25 c && R b c

def branches : List Branch := containers.flatMap fun R =>
  let t := compatible R
  (prune t sides).map fun v => (v,t)

private theorem here {n} (i : Fin n) : i ∈ List.finRange n := by
  simp [List.finRange,List.mem_ofFn]

private theorem fits {R : Container} {a b c : Colour} (p : side 7 a = side 7 b)
    (q : side 25 a = side 25 c) (h : R b c) : (a,b,c) ∈ compatible R := by
  refine List.mem_filter.mpr ⟨?_,by simp [p,q,h]⟩
  exact List.mem_flatMap.mpr ⟨a,here a,List.mem_flatMap.mpr ⟨b,here b,
    List.mem_map.mpr ⟨c,here c,rfl⟩⟩⟩

variable {n t : Nat} (f : Fin n → Fin n → Colour)

def realized (x y z : Fin n) (d : Branch) :=
  (∀ u, x ≠ u → y ≠ u → z ≠ u → (f x u,f y u,f z u) ∈ d.1) ∧
  (f y z, f x z, f x y) ∈ d.2

theorem cover (hf : Balanced n t f) (avoid : ¬ Rainbow f)
    {x y z} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hxy : Twins f 7 x y) (hxz : Twins f 25 x z) :
    ∃ d ∈ branches, realized f x y z d := by
  obtain ⟨R,hR,h⟩ := contained f hf avoid y z yz
  let A := fun v : Cols => ∃ u, x ≠ u ∧ y ≠ u ∧ z ≠ u ∧ v = (f x u,f y u,f z u)
  have ex : ∀ v w, A v → A w → complementary v w = false := by
    rintro _ _ ⟨u,xu,yu,zu,rfl⟩ ⟨v,xv,yv,zv,rfl⟩
    exact noComplement f hf avoid x y z u v xy xz yz xu yu zu xv yv zv
  obtain ⟨ts,hm,inc⟩ := preserve A ex sides (compatible R) (by
    rintro _ ⟨u,xu,yu,zu,rfl⟩
    exact fits (hxy u xu yu) (hxz u xu zu) (h u yu zu))
  refine ⟨(ts,compatible R),List.mem_flatMap.mpr ⟨R,hR,List.mem_map.mpr ⟨ts,hm,rfl⟩⟩,
    fun u xu yu zu => inc _ ⟨u,xu,yu,zu,rfl⟩,?_⟩
  have g := hxz y xy yz.symm
  have k := h x xy.symm xz.symm
  rw [hf.1 z y] at g
  rw [hf.1 y x,hf.1 z x,(properties hR _ _).2] at k
  exact fits (hxy z xz yz).symm g.symm k

abbrev Matrix := Colour → Colour → Int
def diag (s : Int) : Matrix := fun a b => s * (if a=b then 1 else 0)
def delta (i j : Colour) (s : Int) : Matrix := fun a b =>
  s * ((if a=b then 1 else 0) + (if a=i ∧ b=j then 1 else 0) - (if a=j ∧ b=i then 1 else 0))

def dual (d : Branch) (w : Six.Row) (U V W : Matrix) (h : Int) : Bool :=
  d.1.all (fun (a,b,c) => X w a + Y w b + Z w c ≤ U a b + V a c + W b c) &&
  d.2.all (fun (c,b,a) => lost w a b c + h ≤ U a a + U b c + V b b + V a c + W c c + W a b)

theorem applyDual (hf : Balanced n t f) {x y z : Fin n} (xy : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) {d} (rd : realized f x y z d) {w U V W h} (good : dual d w U V W h) :
    (t:Int)*mass w + h ≤ charge f x y U + charge f x z V + charge f y z W := by
  obtain ⟨ho,hi⟩ := Bool.and_eq_true_iff.mp good
  apply wedge_sum f hf x y z xy xz yz (X w) (Y w) (Z w) U V W h
  · intro u xu yu zu
    exact of_decide_eq_true (List.all_eq_true.mp ho (f x u,f y u,f z u) (rd.1 u xu yu zu))
  · exact of_decide_eq_true (List.all_eq_true.mp hi (f y z,f x z,f x y) rd.2)

def rows := Six.parse (include_str "../certificates/k23_cycles_weights.txt")
def index (w : Six.Row) (n : Nat) : Colour := ⟨w[n]!.toNat % 6, by omega⟩

def passes (d : Branch) (w : Six.Row) : Bool :=
  let i := index w 0
  let j := index w 1
  let a := w.extract 2 21
  let b := w.extract 21 40
  i != j && decide (0 < mass a) && decide (0 < mass b) &&
  dual d a (delta i j (mass a)) (diag (mass a)) (fun _ _ => 0) 0 &&
  dual d b (diag (mass b)) (delta i j (mass b)) (fun _ _ => 0) 0

theorem cycleCheck : branches.length = 528 ∧
    (branches.all fun d => rows.any (passes d)) = true := by native_decide
end K23.Wedge
