import K23FixedSound
import K23Estimates
namespace K23.Wedge
open Trace Triangle DegreeSix

def ell (w : Six.Row) := (if w.size == 58 then 24*Six.D else 0)-w[21]!
def tripleNat (a b c : Colour) : Six.Triple := (a.val,b.val,c.val)
def Realizes (f : Coloring) (x y z : V) (d : Six.Case) :=
  (∀ u, x ≠ u → y ≠ u → z ≠ u → tripleNat (f x u) (f y u) (f z u) ∈ d.1) ∧
  tripleNat (f x y) (f x z) (f y z) ∈ d.2

private theorem arcdiag (w : Six.Row) (i : Colour) (k : Nat) :
    arcMatrix w k i i = w[19+k]! := by simp [arcMatrix,Six.arc]

private def X₀ (w : Six.Row) (i : Colour) := w[i.val]!
private def Y₀ (w : Six.Row) (i : Colour) := w[6+i.val]!
private def Z₀ (w : Six.Row) (i : Colour) := w[12+i.val]!
private def mass₀ (w : Six.Row) := total palette (X₀ w) + total palette (Y₀ w) + total palette (Z₀ w)
private theorem massTable :
    ((Six.fixed ++ Six.normal).all fun w => mass₀ w == Six.sum w 0 18) = true := by native_decide

theorem linear_sound {f : Coloring} (hf : Balanced 37 6 f) {x y z : V}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {d : Six.Case} (rd : Realizes f x y z d) {w : Six.Row}
    (hw : w ∈ Six.fixed ++ Six.normal)
    (ho : d.1.all (Six.ordinary w))
    (hi : Six.internal w (tripleNat (f x y) (f x z) (f y z))) :
    Six.base w - ell w * (count f y z : Int) ≤
      Six.D * rawNorm f y z + charge f x y (arcMatrix w 0) +
        charge f x z (arcMatrix w 1) := by
  let U := arcMatrix w 0
  let V₀ := arcMatrix w 1
  let W := fun i j => dotMatrix w i j + diag (ell w) i j
  have h := wedge_sum f hf x y z xy xz yz (X₀ w) (Y₀ w) (Z₀ w) U V₀ W
      (w[18]! + dotMatrix w (f y z) (f y z)) (by
    intro u xu yu zu
    have v := of_decide_eq_true (List.all_eq_true.mp ho _ (rd.1 u xu yu zu))
    simp only [Six.ordinary,Six.rhs,tripleNat] at v
    simp only [X₀,Y₀,Z₀,U,V₀,W,arcMatrix,dotMatrix,diag,ell]
    by_cases e : f y u = f z u <;> simp [e,Fin.val_inj] at v ⊢ <;> omega) (by
    dsimp only
    have v := of_decide_eq_true hi
    simp only [Six.internal,Six.rhs,tripleNat] at v
    simp only [X₀,Y₀,Z₀,lost,U,V₀,W,arcdiag,dotMatrix,diag,ell]
    by_cases e : f x y = f x z <;> simp [e,Fin.val_inj,arcMatrix] at v ⊢ <;> omega)
  have wc : charge f y z W = rawDot f y z (dotMatrix w) +
      dotMatrix w (f y z) (f y z) + ell w * (count f y z : Int) := by
    unfold W
    rw [charge_add,charge_raw]
    unfold diag count
    rw [charge_diag]
  rw [wc] at h
  have b := raw_dot_bound f y z hf yz w
  rw [base_eq w hw, ←eq_of_beq (List.all_eq_true.mp massTable w hw)]
  change 6 * mass₀ w + w[18]! - penalty w - ell w * ↑(count f y z) ≤ _
  change 6 * mass₀ w + (w[18]! + dotMatrix w (f y z) (f y z)) ≤ _ at h
  dsimp only [U,V₀] at h
  omega

end K23.Wedge
