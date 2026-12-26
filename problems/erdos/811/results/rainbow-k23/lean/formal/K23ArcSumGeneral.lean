import K23Bound

/-! Total multiplicity of a directed colour transition at a fixed pole. -/
namespace K23.GeneralCycles

theorem arcSum {t : Nat} (f : Fin (6*t+1) → Fin (6*t+1) → Colour) (hf : Balanced (6*t+1) t f) (x : Fin (6*t+1)) (i j : Colour)
    (ne : i ≠ j) :
    Paths.total (List.finRange (6*t+1)) (fun y => comparison f x y i j) = t*t := by
  have cast (s : List (Fin (6*t+1))) (p : Fin (6*t+1) → Nat) :
      (Paths.total s p : Int) = Trace.total s (fun y => (p y : Int)) := by
    induction s <;> simp_all [Paths.total,Trace.total]
  have col (z : Fin (6*t+1)) : Trace.total (List.finRange (6*t+1)) (fun y => Trace.edge f j y z) = t := by
    have h := Trace.row_sum f hf j z
    change Trace.total _ _ = (t : Int) at h
    rw [←h]
    congr 1
    funext y
    unfold Trace.edge
    rw [hf.1 y z]
    simp [ne_comm]
  have raw (y : Fin (6*t+1)) : (comparison f x y i j : Int) =
      Trace.raw (List.finRange (6*t+1)) (Trace.edge f) x y i j := by
    rw [←DegreeSix.sameEntries]
    unfold Trace.comparison Trace.augmented
    rw [if_neg (fun e => ne (e.1.symm.trans e.2)),Int.add_zero]
  apply Int.ofNat_inj.mp
  rw [cast]
  simp only [raw,Trace.raw]
  rw [Trace.swap]
  simp only [←Trace.lmul,col]
  rw [←Trace.mul,Trace.row_sum f hf]
  rfl

end K23.GeneralCycles
