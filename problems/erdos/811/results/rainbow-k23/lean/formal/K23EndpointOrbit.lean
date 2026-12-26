import K23Wedge
import K23Different

/-! The finite certificate test on the support branches realized by colourings. -/
namespace K23.Wedge
open Triangle

def certificateCase (d : Branch) : Six.Case :=
  (d.1.map (fun (a,b,c) => (a.val,b.val,c.val)),
   d.2.map (fun (c,b,a) => (a.val,b.val,c.val)))

private def actionMap (a : Array Nat) (i : Colour) : Colour :=
  ⟨a[i.val]! % 6, Nat.mod_lt _ (by decide)⟩

private def moved (p : Colour → Colour) (s : Bool) (d : Branch) : Branch :=
  (d.1.map (fun (a,b,c) => if s then (p a,p c,p b) else (p a,p b,p c)),
   d.2.map (fun (c,b,a) => if s then (p c,p a,p b) else (p c,p b,p a)))

theorem realized_case {n : Nat} {f : Fin n → Fin n → Colour} {x y z} {d : Branch}
    (rd : realized f x y z d) :
    (∀ u, x ≠ u → y ≠ u → z ≠ u →
      ((f x u).val,(f y u).val,(f z u).val) ∈ (certificateCase d).1) ∧
      ((f x y).val,(f x z).val,(f y z).val) ∈ (certificateCase d).2 :=
  ⟨fun u xu yu zu => List.mem_map.mpr ⟨_,rd.1 u xu yu zu,rfl⟩,
    List.mem_map.mpr ⟨_,rd.2,rfl⟩⟩

private instance (p : Colour → Colour) : Decidable (inj p) := by
  unfold inj
  infer_instance

private instance (p : Colour → Colour) : Decidable (onto p) := by
  unfold onto
  infer_instance

private theorem orbit_test : (branches.all fun d =>
    Six.actions.any fun (a,s) => decide (inj (actionMap a)) &&
      decide (onto (actionMap a)) && Six.check (certificateCase (moved (actionMap a) s d))) = true := by
  native_decide

private theorem move_realized {n t : Nat} {f : Fin n → Fin n → Colour}
    (hf : Balanced n t f) {x y z} {d : Branch} (rd : realized f x y z d)
    (p : Colour → Colour) (s : Bool) :
    realized (recolour f p) x (if s then z else y) (if s then y else z) (moved p s d) := by
  cases s
  · exact ⟨fun u xu yu zu => List.mem_map.mpr ⟨_,rd.1 u xu yu zu,rfl⟩,
      List.mem_map.mpr ⟨_,rd.2,rfl⟩⟩
  · refine ⟨fun u xu zu yu => List.mem_map.mpr ⟨_,rd.1 u xu yu zu,rfl⟩,
      List.mem_map.mpr ⟨_,rd.2,?_⟩⟩
    simp only [if_true, recolour, hf.1 y z]

theorem certified_orbit {n t : Nat} {f : Fin n → Fin n → Colour}
    (hf : Balanced n t f) {x y z} {d : Branch} (hd : d ∈ branches) (rd : realized f x y z d) :
    ∃ (p : Colour → Colour) (swap : Bool) (e : Branch),
      inj p ∧ onto p ∧
      realized (recolour f p) x (if swap then z else y) (if swap then y else z) e ∧
      Six.check (certificateCase e) = true := by
  obtain ⟨⟨a,s⟩,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp orbit_test d hd)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨actionMap a,s,moved (actionMap a) s d,h.1.1,h.1.2,move_realized hf rd _ _,h.2⟩

end K23.Wedge

namespace K23.DegreeSix

open Wedge

theorem prices_recolour (f : Coloring) (p : Colour → Colour)
    (ii : inj p) (sur : onto p) (x y : V) :
    prices (recolour f p) x y = prices f x y := by
  have h : count (recolour f p) x y = count f x y := counts f p ii x y
  simp only [prices,fee,h,cheap_eq f x y ii sur]

theorem costs_recolour (f : Coloring) (p : Colour → Colour)
    (ii : inj p) (sur : onto p) (x y : V) :
    costs (recolour f p) x y = costs f x y := by
  have h : count (recolour f p) x y = count f x y := counts f p ii x y
  simp only [costs,h,energy_recolour f p ii sur]

theorem energy_sym {f : Coloring} (hf : Balanced 37 6 f) (x y : V) :
    Trace.energy f x y = Trace.energy f y x := by
  let A := Trace.comparison f x y
  let B := Trace.comparison f y x
  have transpose (i j : Colour) : A i j = B j i := by
    unfold A B
    rw [sameEntries, sameEntries, comparison_swap f x y hf]
  have ht : Trace.tr A = Trace.tr B := by
    unfold Trace.tr
    simp only [transpose]
  have hn : Trace.norm A = Trace.norm B := by
    unfold Trace.norm Trace.pairs
    rw [Trace.swap]
    simp only [transpose]
  change 4500000 + 100000*(Trace.gain A - 2*(Trace.tr A - A (f x y) (f x y))) +
    3793000*(6-Trace.tr A) = _
  change _ = 4500000 + 100000*(Trace.gain B - 2*(Trace.tr B - B (f y x) (f y x))) +
    3793000*(6-Trace.tr B)
  unfold Trace.gain
  rw [ht,hn,transpose,hf.1 x y]

theorem costs_sym {f : Coloring} (hf : Balanced 37 6 f) (x y : V) :
    costs f x y = costs f y x := by
  simp only [costs,count_sym f hf x y,energy_sym hf x y,ne_comm]

def CertifiedEndpoint : Prop :=
  ∀ {f : Coloring} {x y z : V} {d : Six.Case}, Balanced 37 6 f → ¬ Rainbow f →
    x ≠ y → x ≠ z → y ≠ z → count f x y ≤ 5 → count f x z ≤ 5 →
    4 ≤ count f y z → count f y z ≤ 9 →
    ((∀ u, x ≠ u → y ≠ u → z ≠ u →
      ((f x u).val,(f y u).val,(f z u).val) ∈ d.1) ∧
      ((f x y).val,(f x z).val,(f y z).val) ∈ d.2) →
    Six.check d = true → min (prices f x y) (prices f x z) ≤ costs f y z

theorem different_of_certified (endpoint : CertifiedEndpoint) {f : Coloring}
    (hf : Balanced 37 6 f) (avoid : ¬ Rainbow f) : Different f := by
  intro y x z yz yx zx a b lo hi s hs r hr ne tsy trz
  have xy := yx.symm
  have xz := zx.symm
  have ts : Cut.Twins f s x y := fun u xu yu => (tsy u yu xu).symm
  have tr : Cut.Twins f r x z := fun u xu zu => (trz u zu xu).symm
  obtain ⟨p,ip,sp,hp,hq⟩ := normalize hs hr ne
  let g := recolour f p
  have hg := balanced f p hf ip sp
  have ga := avoids f p avoid ip
  obtain ⟨d,hd,rd⟩ := cover g hg ga xy xz yz (twins f p ts hp) (twins f p tr hq)
  obtain ⟨q,sw,e,iq,sq,he,hcheck⟩ := certified_orbit hg hd rd
  let k := recolour g q
  have hk := balanced g q hg iq sq
  have ka := avoids g q ga iq
  have kc (u v) : count k u v = count f u v :=
    (counts g q iq u v).trans (counts f p ip u v)
  have kp (u v) : prices k u v = prices f u v :=
    (prices_recolour g q iq sq u v).trans (prices_recolour f p ip sp u v)
  have kt (u v) : costs k u v = costs f u v :=
    (costs_recolour g q iq sq u v).trans (costs_recolour f p ip sp u v)
  have first : count k x y ≤ 5 := by rw [kc, count_sym f hf x y]; exact a
  have second : count k x z ≤ 5 := by rw [kc, count_sym f hf x z]; exact b
  have kl : 4 ≤ count k y z := by rw [kc]; exact lo
  have ku : count k y z ≤ 9 := by rw [kc]; exact hi
  cases sw
  · have h := endpoint hk ka xy xz yz first second kl ku (realized_case he) hcheck
    change min (prices k x y) (prices k x z) ≤ costs k y z at h
    rw [kp,kp,kt,prices_sym hf x y,prices_sym hf x z] at h
    exact h
  · have kl' : 4 ≤ count k z y := by rw [count_sym k hk z y]; exact kl
    have ku' : count k z y ≤ 9 := by rw [count_sym k hk z y]; exact ku
    have h := endpoint hk ka xz xy yz.symm second first kl' ku' (realized_case he) hcheck
    change min (prices k x z) (prices k x y) ≤ costs k z y at h
    rw [kp,kp,kt,Int.min_comm,costs_sym hf z y,prices_sym hf x y,prices_sym hf x z] at h
    exact h

end K23.DegreeSix
