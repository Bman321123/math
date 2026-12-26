import K23Charge
import K23Wedge

namespace K23.Wedge
open Triangle Cut
variable {n t : Nat} (f : Fin n → Fin n → Colour)

def arc (t : Nat) (x y z : Fin n) (i j : Colour) :=
  t + comparison f x y j i ≤ agreement f x y + agreement f x z + comparison f x y i j

theorem normalizedArc (hf : Balanced n t f) (avoid : ¬ Rainbow f)
    {x y z} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hxy : Twins f 7 x y) (hxz : Twins f 25 x z) :
    ∃ i j, i ≠ j ∧ arc f t x y z i j ∧ arc f t x z y i j := by
  obtain ⟨d,hd,rd⟩ := cover f hf avoid xy xz yz hxy hxz
  obtain ⟨w,_,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp cycleCheck.2 d hd)
  simp only [passes,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨ne,sa⟩,sb⟩,first⟩,second⟩ := test
  have l := applyDual f hf xy xz yz rd first
  have r := applyDual f hf xy xz yz rd second
  unfold diag delta at l r
  rw [charge_delta _ _ _ _ _ _ ne,charge_diag,charge_zero, Int.add_zero,Int.add_zero,
    ←Int.mul_add,Int.mul_comm (t:Int)] at l
  rw [charge_diag,charge_delta _ _ _ _ _ _ ne,charge_zero,Int.add_zero,Int.add_zero,
    ←Int.mul_add,Int.mul_comm (t:Int)] at r
  have la := Int.le_of_mul_le_mul_left l sa
  have rb := Int.le_of_mul_le_mul_left r sb
  refine ⟨_,_,ne,?_,?_⟩ <;> unfold arc agreement <;> omega

theorem shared (hf : Balanced n t f) (avoid : ¬ Rainbow f)
    {x y z} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {a b} (ha : a ∈ sides) (hb : b ∈ sides) (diff : a ≠ b)
    (hxy : Twins f a x y) (hxz : Twins f b x z) :
    ∃ i j, i ≠ j ∧ arc f t x y z i j ∧ arc f t x z y i j := by
  obtain ⟨p,ii,sur,hp,hq⟩ := normalize ha hb diff
  obtain ⟨i,j,ne,l,r⟩ := normalizedArc (recolour f p) (balanced f p hf ii sur)
    (avoids f p avoid ii) xy xz yz (twins f p hxy hp) (twins f p hxz hq)
  obtain ⟨a,rfl⟩ := preimage sur i
  obtain ⟨b,rfl⟩ := preimage sur j
  unfold arc at l r
  simp only [counts f p ii,comp f p ii] at l r
  exact ⟨a,b,fun h => ne (congrArg p h),l,r⟩
end K23.Wedge
