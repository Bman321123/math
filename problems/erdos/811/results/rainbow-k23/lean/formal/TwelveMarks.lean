import TwelveCycles
import TwelveMarkedGraph

namespace K23.DegreeTwelve
open DegreeSix (skew)

def lowMark (f : Coloring) (x y : V) : Bool :=
  small f 5 x y && decide (∀ i l : Colour,
    count f x y + skew (comparison f x y i l) (comparison f x y l i) < 6)

def markPay (f : Coloring) (x y : V) : Int :=
  931680*(if small f 5 x y then 1 else 0) + 3602496*(if lowMark f x y then 1 else 0)

theorem marked_sum {f : Coloring} (hf : Balanced 73 12 f) (avoid : ¬Rainbow f) :
    Trace.off (markPay f) ≤ 465840*73*73 := by
  have es (x y : V) : small f 5 x y = small f 5 y x := by
    simp only [small,count_sym hf x y,ne_comm (a:=x) (b:=y)]
  have ms (x y : V) : lowMark f x y = lowMark f y x := by
    simp only [lowMark,es x y,count_sym hf x y,comparison_swap f x y hf]
    simp [skew,Nat.add_comm]
  have sub (x y : V) (h : lowMark f x y) : small f 5 x y := (Bool.and_eq_true_iff.mp h).1
  have ne (x y : V) (h : small f 5 x y) : x ≠ y := (of_decide_eq_true h).1
  have free : ∀ x y z, small f 5 x y → small f 5 x z → small f 5 y z → False := by
    intro x y z xy xz yz
    simp only [small,decide_eq_true_eq] at xy xz yz
    have bad : 26 ≤ count f x y + count f x z + count f y z :=
      Triangle.low_triangle f hf (by decide) avoid x y z xy.1 xz.1 yz.1
        (show count f x y < 12 by omega) (show count f x z < 12 by omega) (show count f y z < 12 by omega)
    omega
  have cap := capProof hf avoid
  have better (x y : V) (h : lowMark f x y) :
      Paths.degree (List.finRange 73) (small f 5) x +
        Paths.degree (List.finRange 73) (small f 5) y ≤ 15 := by
    apply cap 5 (by decide) (by decide) x y
    obtain ⟨e,c⟩ := Bool.and_eq_true_iff.mp h
    apply Bool.and_eq_true_iff.mpr
    refine ⟨e,decide_eq_true (fun i l => ?_)⟩
    have h := of_decide_eq_true c i l
    omega
  have h := Paths.markedGraphTwelve (List.finRange 73) (by simp) _ _ es ms sub free better
  have edgeSum (E : V → V → Bool) (ne : ∀ x y, E x y → x ≠ y) :
      Trace.off (fun x y => if E x y then 1 else 0) =
      ↑(Paths.total (List.finRange 73) (Paths.degree (List.finRange 73) E)) := by
    have h := Paths.count_steps (fun (_ _ : V) => 0) E ne
    rw [Trace.off_const] at h
    simpa using h.symm
  unfold markPay
  rw [Trace.off_add,Trace.off_scale,Trace.off_scale,edgeSum _ ne,edgeSum _ (fun x y h => ne x y (sub x y h))]
  omega

end K23.DegreeTwelve
