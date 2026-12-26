import K23TwinSize
import K23Shared

namespace K23.GeneralCycles
open Wedge
open BinarySplits (V Colouring vertices twinGraph twin_size binary)
open DegreeSix (skew)
variable {t : Nat}
abbrev count := @Triangle.agreement (6*t+1)
def limit (t : Nat) := 1+3*t/2

theorem count_sym {f : Colouring t} (hf : Balanced (6*t+1) t f) (x y : V t) :
    count f x y = count f y x := by
  unfold count Triangle.agreement
  simp only [comparison_swap f x y hf]


def small (f : Colouring t) (j : Nat) (x y : V t) : Bool :=
  decide (x ≠ y ∧ count f x y ≤ j)

def mark (f : Colouring t) (j : Nat) (x y : V t) : Bool :=
  small f j x y && decide (∀ i l : Colour,
    count f x y + skew (comparison f x y i l) (comparison f x y l i) < t-j)

def cap (f : Colouring t) : Prop :=
  ∀ j, 2*j < t → ∀ x y, mark f j x y →
    Paths.degree (vertices t) (small f j) x +
    Paths.degree (vertices t) (small f j) y ≤ limit t

private theorem forceSplit {f : Colouring t} (hf : Balanced (6*t+1) t f) (avoid : ¬ Rainbow f)
    {s j x y z} (hs : s ∈ Triangle.sides) (hxy : Cut.Twins f s x y)
    (hj : 2*j < t) (m : mark f j x y) (e : small f j x z) : Cut.Twins f s x z := by
  by_cases same : y = z
  · exact same ▸ hxy
  obtain ⟨sm,test⟩ := Bool.and_eq_true_iff.mp m
  obtain ⟨xy,_⟩ := of_decide_eq_true sm
  obtain ⟨xz,hk⟩ := of_decide_eq_true e
  have low : sumSix (fun i => comparison f x z i i) < t :=
    Nat.lt_of_le_of_lt hk (by omega)
  obtain ⟨r,hr,hxz⟩ := Triangle.oriented f hf avoid xz low
  by_cases diff : s = r
  · exact diff.symm ▸ hxz
  obtain ⟨i,l,_,h,_⟩ := shared f hf avoid xy xz same hs hr diff hxy hxz
  have k := of_decide_eq_true test i l
  unfold Wedge.arc Triangle.agreement at h
  unfold count Triangle.agreement skew at k
  unfold count Triangle.agreement at hk
  omega

private theorem markSym {f : Colouring t} (hf : Balanced (6*t+1) t f)
    (j : Nat) (x y : V t) : mark f j x y = mark f j y x := by
  simp only [mark, small, count_sym hf x y, comparison_swap f x y hf,
    ne_comm (a:=x) (b:=y)]
  simp [skew,Nat.add_comm]

theorem capProof {f : Colouring t} (hf : Balanced (6*t+1) t f) (ht : 2 ≤ t) (avoid : ¬ Rainbow f) :
    cap f := by
  intro j hj x y m
  obtain ⟨xy,hk⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp m).1
  have low : sumSix (fun i => comparison f x y i i) < t :=
    Nat.lt_of_le_of_lt hk (by omega)
  obtain ⟨s,hs,hxy⟩ := Triangle.oriented f hf avoid xy low
  have twins := Cut.twinsEquivalence f hf s
  have rev := twins.symm hxy
  have mm : mark f j y x := (markSym hf j x y) ▸ m
  refine Nat.le_trans ?_ (twin_size hf avoid (by omega) hs x)
  unfold Paths.degree
  rw [← Paths.add]
  apply Paths.mono
  intro z _
  have binaryTwin (h : Cut.Twins f s x z) : twinGraph f s x z := by
    apply decide_eq_true
    intro u xu zu
    simp [binary,xu,zu,h u xu zu]
  by_cases a : small f j x z
  · have b : ¬ small f j y z := by
      intro b
      obtain ⟨xz,l⟩ := of_decide_eq_true a
      obtain ⟨yz,r⟩ := of_decide_eq_true b
      have big : 2*t+2 ≤ count f x y + count f x z + count f y z :=
        Triangle.low_triangle f hf ht avoid x y z xy xz yz
          (by unfold count at hk; omega) (by unfold count at l; omega)
          (by unfold count at r; omega)
      omega
    simp [a,b,binaryTwin (forceSplit hf avoid hs hxy hj m a)]
  · by_cases b : small f j y z
    · simp [a,b,binaryTwin (twins.trans hxy (forceSplit hf avoid hs rev hj mm b))]
    simp [a,b]
end K23.GeneralCycles
