import TwelveEnergy

/-! Total multiplicity of a directed colour transition at a fixed pole. -/
namespace K23.DegreeTwelve

theorem arcSum (f : Coloring) (hf : Balanced 73 12 f) (x : V) (i j : Colour)
    (ne : i ≠ j) :
    Paths.total (List.finRange 73) (fun y => comparison f x y i j) = 144 := by
  have cast (s : List V) (p : V → Nat) :
      (Paths.total s p : Int) = Trace.total s (fun y => (p y : Int)) := by
    induction s <;> simp_all [Paths.total,Trace.total]
  have col (z : V) : Trace.total (List.finRange 73) (fun y => Trace.edge f j y z) = 12 := by
    have h := Trace.row_sum f hf j z
    change Trace.total _ _ = (12 : Int) at h
    rw [←h]
    congr 1
    funext y
    unfold Trace.edge
    rw [hf.1 y z]
    simp [ne_comm]
  have raw (y : V) : (comparison f x y i j : Int) =
      Trace.raw (List.finRange 73) (Trace.edge f) x y i j := by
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

end K23.DegreeTwelve
