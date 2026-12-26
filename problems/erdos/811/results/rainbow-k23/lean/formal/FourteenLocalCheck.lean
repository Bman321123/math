import FourteenLocalFast

namespace K23.DegreeFourteen

private theorem fast_table : (lowQuads.all fun u => lowQuads.all fun v => fastTest u v) = true := by
  native_decide

theorem local_table : LocalTable := by
  apply List.all_eq_true.mpr
  intro u hu
  apply List.all_eq_true.mpr
  intro v hv
  exact test_of_fast u v (List.all_eq_true.mp (List.all_eq_true.mp fast_table u hu) v hv)

end K23.DegreeFourteen
