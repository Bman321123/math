import TenSpecial

namespace K23.DegreeTen
open Wedge

noncomputable def specialEdge (f : Coloring) (x y : V) : Bool := by
  classical
  exact decide (Special f x y)

theorem specialEdge_iff (f : Coloring) (x y : V) : specialEdge f x y ↔ Special f x y := by
  classical
  unfold specialEdge
  exact decide_eq_true_iff

noncomputable def specialPay (f : Coloring) (x y : V) : Int :=
  if specialEdge f x y then 1000000 else 0

private theorem special_twins {f : Coloring} (hf : Balanced 61 10 f) (avoid : ¬Rainbow f)
    {x y : V} {s : Triangle.Mask} (hs : s ∈ Triangle.sides) (tw : Cut.Twins f s x y)
    (la : LimitedAcross f s x y) (xy : x ≠ y) (a : count f x y ≤ 4) (qa : CanRaise f x y)
    (z : V) (b : Special f x z) : Cut.Twins f s x z := by
  by_cases eq : y=z
  · exact eq ▸ tw
  obtain ⟨⟨xz,b,qb⟩,r,hr,tz,lb⟩ := b
  have id := special_same hf avoid hs hr tw tz la lb xy xz a b qa qb eq
  exact id.symm ▸ tz

private theorem degree_cap {f : Coloring} (hf : Balanced 61 10 f) (avoid : ¬Rainbow f)
    {x y : V} (e : Special f x y) :
    Paths.degree TwinsTen.vertices (specialEdge f) x +
      Paths.degree TwinsTen.vertices (specialEdge f) y ≤ 13 := by
  obtain ⟨⟨xy,k,q⟩,s,hs,tw,lim⟩ := e
  obtain ⟨⟨yx,k',q'⟩,r,hr,tr,lim'⟩ := special_sym hf x y ⟨⟨xy,k,q⟩,s,hs,tw,lim⟩
  have limRev : LimitedAcross f s y x := by
    intro i j k ne eq neq
    rw [comparison_swap f y x hf i j,comparison_swap f y x hf k k]
    exact lim j i k ne.symm eq.symm (fun h => neq (eq.trans h))
  let rel := Cut.twinsEquivalence f hf s
  have tx (z : V) (h : specialEdge f x z) : Cut.Twins f s x z :=
    special_twins hf avoid hs tw lim xy k q z ((specialEdge_iff f x z).mp h)
  have ty (z : V) (h : specialEdge f y z) : Cut.Twins f s x z :=
    rel.trans tw (special_twins hf avoid hs (rel.symm tw) limRev yx k' q' z ((specialEdge_iff f y z).mp h))
  refine Nat.le_trans ?_ (sizeBound hf avoid hs x)
  unfold Paths.degree
  rw [←Paths.add]
  apply Paths.mono
  intro z _
  have bt (t : Cut.Twins f s x z) : TwinsTen.twin (WedgeTen.binary f s) x z := by
    apply TwinsTen.twin_iff.mpr
    intro u xu zu
    simp [WedgeTen.binary,xu,zu,t u xu zu]
  by_cases a : specialEdge f x z
  · have b : ¬specialEdge f y z := by
      intro b
      obtain ⟨xz,kx,_⟩ := ((specialEdge_iff f x z).mp a).1
      obtain ⟨yz,ky,_⟩ := ((specialEdge_iff f y z).mp b).1
      have bad : 22 ≤ count f x y + count f x z + count f y z :=
        Triangle.low_triangle f hf (by decide) avoid x y z xy xz yz
          (show count f x y < 10 by omega) (show count f x z < 10 by omega) (show count f y z < 10 by omega)
      omega
    simp [a,b,bt (tx z a)]
  · by_cases b : specialEdge f y z
    · simp [a,b,bt (ty z b)]
    · simp [a,b]

theorem special_sum {f : Coloring} (hf : Balanced 61 10 f) (avoid : ¬Rainbow f) :
    2 * Trace.off (specialPay f) ≤ 61 * 13000000 := by
  let E := specialEdge f
  let d := Paths.degree TwinsTen.vertices E
  have sym (x y : V) : E x y = E y x := by
    apply Bool.eq_iff_iff.mpr
    change (specialEdge f x y = true) ↔ (specialEdge f y x = true)
    rw [show (specialEdge f x y = true) ↔ Special f x y from specialEdge_iff f x y,
        show (specialEdge f y x = true) ↔ Special f y x from specialEdge_iff f y x]
    exact ⟨special_sym hf x y,special_sym hf y x⟩
  have row (x : V) : d x ≤ 13 := by
    by_cases existsEdge : ∃ y, E x y
    · obtain ⟨y,hy⟩ := existsEdge
      have h := degree_cap hf avoid ((specialEdge_iff f x y).mp hy)
      change d x + d y ≤ 13 at h
      omega
    · have no (y : V) : E x y = false := by
        cases e : E x y
        · rfl
        · exact False.elim (existsEdge ⟨y,e⟩)
      unfold d Paths.degree
      simp only [no,if_false]
      decide
  have bound := Paths.capacity (v := TwinsTen.vertices) E sym (fun x => 13-d x) (by
    intro x y _ _ e
    have h := degree_cap hf avoid ((specialEdge_iff f x y).mp e)
    change d x+d y ≤ 13 at h
    change d y ≤ 13-d x
    omega)
  change Paths.total TwinsTen.vertices d ≤ Paths.total TwinsTen.vertices (fun x => 13-d x) at bound
  have eq : Paths.total TwinsTen.vertices (fun x => d x + (13-d x)) = 61*13 := by
    have h (x : V) : d x + (13-d x) = 13 := by have := row x; omega
    simp only [h]
    decide
  rw [Paths.add] at eq
  have ne (x y : V) (e : E x y) : x ≠ y := ((specialEdge_iff f x y).mp e).1.1
  have h := Paths.count_steps (fun (_ _ : V) => 0) E ne
  rw [Trace.off_const] at h
  have off : Trace.off (fun x y => if E x y then 1 else 0) =
      (Paths.total TwinsTen.vertices d : Int) := by simpa using h.symm
  have Pay : specialPay f = fun x y => 1000000 * (if E x y then 1 else 0) := by
    funext x y
    unfold specialPay E
    split <;> simp
  rw [Pay,Trace.off_scale,off]
  omega

end K23.DegreeTen
