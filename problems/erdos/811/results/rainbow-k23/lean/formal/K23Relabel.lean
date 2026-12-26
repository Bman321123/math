import K23Normalize
import K23Energy
import K23Bound

/-! Invariance of the exact energy under a relabelling of the palette. -/
namespace K23.Wedge
open Triangle

theorem normalize_one {s} (hs : s ∈ sides) :
    ∃ p, inj p ∧ onto p ∧ sends p s 7 := by
  have other : ∃ t ∈ sides, s ≠ t := by
    by_cases h : s = 7
    · exact ⟨25, by native_decide, by rw [h]; decide⟩
    · exact ⟨7, by native_decide, h⟩
  obtain ⟨t,ht,ne⟩ := other
  obtain ⟨p,ii,sur,send,_⟩ := normalize hs ht ne
  exact ⟨p,ii,sur,send⟩

theorem palette_relabel (p : Colour → Colour) (ii : inj p) (sur : onto p)
    (g : Colour → Int) :
    Trace.total Trace.palette g = Trace.total Trace.palette (fun i => g (p i)) := by
  let h := fun i j => if j = p i then g j else 0
  have row (i : Colour) : Trace.total Trace.palette (h i) = g (p i) := by
    unfold h
    simp only [eq_comm (a := _) (b := p i)]
    exact Trace.delta (p i) g
  have col (j : Colour) : Trace.total Trace.palette (fun i => h i j) = g j := by
    obtain ⟨k,rfl⟩ := preimage sur j
    simp only [h, eq ii]
    exact Trace.delta k (fun _ => g (p k))
  have both := Trace.swap Trace.palette Trace.palette h
  simp only [row,col] at both
  exact both.symm

theorem energy_recolour (f : DegreeSix.Coloring) (p : Colour → Colour)
    (ii : inj p) (sur : onto p) (x y : Fin 37) :
    Trace.energy (recolour f p) x y = Trace.energy f x y := by
  let A := Trace.comparison (recolour f p) x y
  let B := Trace.comparison f x y
  have entries (i j : Colour) : A (p i) (p j) = B i j := by
    unfold A B
    rw [DegreeSix.sameEntries, DegreeSix.sameEntries, comp f p ii]
  have trace : Trace.tr A = Trace.tr B := by
    unfold Trace.tr
    rw [palette_relabel p ii sur (fun i => A i i)]
    simp only [entries]
  have norm : Trace.norm A = Trace.norm B := by
    unfold Trace.norm Trace.pairs
    rw [palette_relabel p ii sur (fun i => Trace.total Trace.palette fun j => A i j * A i j)]
    congr 1
    funext i
    rw [palette_relabel p ii sur (fun j => A (p i) j * A (p i) j)]
    simp only [entries]
  change 4500000 + 100000*(Trace.gain A - 2*(Trace.tr A - A (p (f x y)) (p (f x y)))) +
    3793000*(6-Trace.tr A) = _
  unfold Trace.gain
  rw [entries,trace,norm]
  rfl

end K23.Wedge
