import TenSpecialSound
import TenCycles
import TenPrices

namespace K23.DegreeTen
open Wedge

def Special (f : Coloring) (x y : V) : Prop :=
  (x ≠ y ∧ count f x y ≤ 4 ∧ CanRaise f x y) ∧
    ∃ s ∈ Triangle.sides, Cut.Twins f s x y ∧ LimitedAcross f s x y

theorem special_sym {f : Coloring} (hf : Balanced 61 10 f) (x y : V)
    (e : Special f x y) : Special f y x := by
  obtain ⟨⟨xy,k,quiet⟩,s,hs,tw,lim⟩ := e
  refine ⟨⟨xy.symm,by rwa [count_sym hf y x],?_⟩,s,hs,fun u yu xu => (tw u xu yu).symm,?_⟩
  · intro i j
    rw [count_sym hf y x,comparison_swap f y x hf i j,comparison_swap f y x hf j i]
    exact quiet j i
  · intro i j k ne eq neq
    rw [comparison_swap f y x hf i j,comparison_swap f y x hf k k]
    exact lim j i k ne.symm eq.symm (fun h => neq (eq.trans h))

private theorem side_nonconstant {s : Triangle.Mask} (hs : s ∈ Triangle.sides) :
    ∃ i j : Colour, Cut.side s i ≠ Cut.side s j := by
  have test : Triangle.sides.all (fun s => Trace.palette.any fun i =>
      Trace.palette.any fun j => Cut.side s i != Cut.side s j) = true := by native_decide
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp (List.all_eq_true.mp test s hs)
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hi
  exact ⟨i,j,bne_iff_ne.mp hj⟩

theorem sends_equiv {p : Colour → Colour} (sur : onto p) {s r : Triangle.Mask}
    (hr : r ∈ Triangle.sides) (h : sends p s r) (i j : Colour) :
    Cut.side s i = Cut.side s j ↔ Cut.side r (p i) = Cut.side r (p j) := by
  refine ⟨fun e => of_decide_eq_true h i j e,?_⟩
  intro e
  apply Classical.byContradiction
  intro ne
  have all (a : Colour) : Cut.side r (p a) = Cut.side r (p i) := by
    by_cases x : Cut.side s a = Cut.side s i
    · exact of_decide_eq_true h a i x
    · have y : Cut.side s a = Cut.side s j := by
        revert x ne
        cases Cut.side s a <;> cases Cut.side s i <;> cases Cut.side s j <;> decide
      exact (of_decide_eq_true h a j y).trans e.symm
  obtain ⟨a,b,ne⟩ := side_nonconstant hr
  obtain ⟨u,rfl⟩ := preimage sur a
  obtain ⟨v,rfl⟩ := preimage sur b
  exact ne ((all u).trans (all v).symm)

theorem limited_recolour {f : Coloring} {p : Colour → Colour} {x y : V}
    (ii : inj p) (sur : onto p) {s r : Triangle.Mask} (hr : r ∈ Triangle.sides) (send : sends p s r) :
    LimitedAcross f s x y → LimitedAcross (recolour f p) r x y := by
  intro h i j k ne eq neq
  obtain ⟨a,rfl⟩ := preimage sur i
  obtain ⟨b,rfl⟩ := preimage sur j
  obtain ⟨c,rfl⟩ := preimage sur k
  simp only [comp f p ii]
  exact h a b c (fun e => ne (congrArg p e)) ((sends_equiv sur hr send a b).mpr eq)
    (fun e => neq ((sends_equiv sur hr send a c).mp e))

theorem raise_recolour {f : Coloring} {p : Colour → Colour} {x y : V}
    (ii : inj p) (sur : onto p) (h : CanRaise f x y) : CanRaise (recolour f p) x y := by
  intro i j
  obtain ⟨a,rfl⟩ := preimage sur i
  obtain ⟨b,rfl⟩ := preimage sur j
  have he : count (recolour f p) x y = count f x y := counts f p ii x y
  simpa only [comp f p ii,he] using h a b

theorem special_same {f : Coloring} (hf : Balanced 61 10 f) (avoid : ¬Rainbow f)
    {x y z : V} {s r : Triangle.Mask} (hs : s ∈ Triangle.sides) (hr : r ∈ Triangle.sides)
    (ta : Cut.Twins f s x y) (tb : Cut.Twins f r x z)
    (la : LimitedAcross f s x y) (lb : LimitedAcross f r x z)
    (xy : x ≠ y) (xz : x ≠ z)
    (a : count f x y ≤ 4) (b : count f x z ≤ 4)
    (qa : CanRaise f x y) (qb : CanRaise f x z) (yz : y ≠ z) :
    s = r := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨p,ip,sp,hp,hq⟩ := normalize hs hr ne
  let g := recolour f p
  have gh := balanced f p hf ip sp
  have ga := avoids f p avoid ip
  have t₀ := twins f p ta hp
  have t₁ := twins f p tb hq
  have l₀ := limited_recolour ip sp (show (7 : Triangle.Mask) ∈ Triangle.sides from by decide) hp la
  have l₁ := limited_recolour ip sp (show (25 : Triangle.Mask) ∈ Triangle.sides from by decide) hq lb
  obtain ⟨d,hd,rd⟩ := cover g gh ga xy xz yz t₀ t₁
  obtain ⟨q,sw,e,iq,sq,send₀,send₁,re,check⟩ := TenSpecial.certified_orbit gh hd rd
  let k := recolour g q
  have kh := balanced g q gh iq sq
  have kc (u v) : count k u v = count f u v := (counts g q iq u v).trans (counts f p ip u v)
  have aa : count k x y ≤ 4 := kc x y ▸ a
  have bb : count k x z ≤ 4 := kc x z ▸ b
  have ra : CanRaise k x y := raise_recolour iq sq (raise_recolour ip sp qa)
  have rb : CanRaise k x z := raise_recolour iq sq (raise_recolour ip sp qb)
  cases sw
  · exact special_test kh xy xz yz re check aa bb ra rb
      (limited_recolour iq sq (by decide) send₀ l₀)
  · exact special_test kh xz xy yz.symm re check bb aa rb ra
      (limited_recolour iq sq (by decide) send₀ l₁)

end K23.DegreeTen
