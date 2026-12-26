import K23TriangleShape
import K23Normalize

namespace K23.Triangle
open Wedge

private theorem normalizedShape :
    (let ps := perms
     sides.all fun p => sides.all fun q => sides.all fun r =>
      !goodShape p q r ||
        ps.any (fun g => sends g p 7 && sends g q 25 && sends g r 35)) = true := by
  native_decide

theorem normalize_shape {p q r : Mask} (hp : p ∈ sides) (hq : q ∈ sides) (hr : r ∈ sides)
    (good : goodShape p q r) :
    ∃ g, inj g ∧ onto g ∧ sends g p 7 ∧ sends g q 25 ∧ sends g r 35 := by
  have hit := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp normalizedShape p hp)
    q hq) r hr
  simp only [good,Bool.not_true,Bool.false_or] at hit
  obtain ⟨g,mg,hg⟩ := List.any_eq_true.mp hit
  have why := (List.mem_filter.mp mg).2
  simp only [Bool.and_eq_true,decide_eq_true_eq] at why hg
  exact ⟨g,why.1,why.2,hg.1.1,hg.1.2,hg.2⟩

end K23.Triangle
