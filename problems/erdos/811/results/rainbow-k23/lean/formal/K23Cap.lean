import K23Class
import K23Shared
import K23Crossing

namespace K23.DegreeSix
open Wedge

theorem sizeBound {f : Coloring} (hf : Balanced 37 6 f) (avoid : ¬ Rainbow f)
    {s} (hs : s ∈ Triangle.sides) (x : V) :
    Paths.degree Twins.vertices (Twins.twin (binary f s)) x ≤ 8 := by
  apply Twins.class_bound _ _ _ (binary_regular hf hs)
  · intro a b ab
    simpa only [Twins.disagreements,Twins.diff,decide_eq_true_eq] using
      binary_crossing hf avoid hs a b ab
  · intro a b
    simp only [binary,hf.1 a b,ne_comm (a:=a) (b:=b)]
  · intro a
    simp [binary]

private theorem forceSplit {f : Coloring} (hf : Balanced 37 6 f) (avoid : ¬ Rainbow f)
    {s j x y z} (hs : s ∈ Triangle.sides) (hxy : Cut.Twins f s x y)
    (hj : j ≤ 2) (m : mark f j x y) (e : small f j x z) : Cut.Twins f s x z := by
  by_cases same : y = z
  · exact same ▸ hxy
  obtain ⟨sm,test⟩ := Bool.and_eq_true_iff.mp m
  obtain ⟨xy,_⟩ := of_decide_eq_true sm
  obtain ⟨xz,hk⟩ := of_decide_eq_true e
  have low : sumSix (fun i => comparison f x z i i) < 6 :=
    Nat.lt_of_le_of_lt hk (by omega)
  obtain ⟨r,hr,hxz⟩ := Triangle.oriented f hf avoid xz low
  by_cases diff : s = r
  · exact diff.symm ▸ hxz
  obtain ⟨i,l,_,h,_⟩ := shared f hf avoid xy xz same hs hr diff hxy hxz
  have k := of_decide_eq_true test i l
  unfold Wedge.arc Triangle.agreement at h
  unfold count skew at k
  unfold count at hk
  omega

private theorem markSym {f : Coloring} (hf : Balanced 37 6 f)
    (j : Nat) (x y : V) : mark f j x y = mark f j y x := by
  simp only [mark, small, count_sym f hf x y, comparison_swap f x y hf,
    ne_comm (a:=x) (b:=y)]
  simp [skew,Nat.add_comm]

theorem capProof {f : Coloring} (hf : Balanced 37 6 f) (avoid : ¬ Rainbow f) :
    cap f := by
  intro j _ hj x y m
  obtain ⟨xy,hk⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp m).1
  have low : sumSix (fun i => comparison f x y i i) < 6 :=
    Nat.lt_of_le_of_lt hk (by omega)
  obtain ⟨s,hs,hxy⟩ := Triangle.oriented f hf avoid xy low
  have twins := Cut.twinsEquivalence f hf s
  have rev := twins.symm hxy
  have mm : mark f j y x := (markSym hf j x y) ▸ m
  refine Nat.le_trans ?_ (sizeBound hf avoid hs x)
  unfold Paths.degree
  rw [← Paths.add]
  apply Paths.mono
  intro z _
  have binaryTwin (h : Cut.Twins f s x z) : Twins.twin (binary f s) x z := by
    apply Twins.twin_iff.mpr
    intro u xu zu
    simp [binary,xu,zu,h u xu zu]
  by_cases a : small f j x z
  · have b : ¬ small f j y z := by
      intro b
      obtain ⟨xz,l⟩ := of_decide_eq_true a
      obtain ⟨yz,r⟩ := of_decide_eq_true b
      have big := Triangle.degreeSix hf avoid x z y xy xz yz (by omega) (by omega)
      omega
    simp [a,b,binaryTwin (forceSplit hf avoid hs hxy hj m a)]
  · by_cases b : small f j y z
    · simp [a,b,binaryTwin (twins.trans hxy (forceSplit hf avoid hs rev hj mm b))]
    simp [a,b]
end K23.DegreeSix
