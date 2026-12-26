import EightResidual

namespace K23.DegreeEight
open Trace

def cutRows := Six.parse (include_str "../certificates/k23_eight_cuts.txt")
def fourPairs : List (Fin 4 × Fin 4) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def fourCuts : List Nat := [1,2,3,4,5,6,7]
def edgeIndex (i : Fin 6) := fourPairs[i.val]!
def isCut (s : Nat) (i j : Fin 4) := s.testBit i.val != s.testBit j.val
def cutCoefficient (w : Six.Row) (s : Nat) := w[5+s]!
def cutCovers (w : Six.Row) (a : Fin 6) :=
  (total fourCuts fun s => if isCut s (edgeIndex a).1 (edgeIndex a).2 then cutCoefficient w s else 0)

def cutAccepts (k : Fin 6 → Nat) (w : Six.Row) : Bool :=
  decide (∀ i : Fin 6, w[i.val]! = (k i : Int) ∧ 2 * residualCount (k i) ≤ cutCovers w i) &&
  decide ((∀ s : Fin 7, 0 ≤ cutCoefficient w (s.val+1)) ∧
    total fourCuts (cutCoefficient w) ≤ 2 * (residualCap : Int))

def labels (k : List Nat) (i : Fin 6) := k[i.val]!
def coveredFour (a b c d e f : Nat) :=
  cutRows.any (cutAccepts (labels [a,b,c,d,e,f]))
def coveredThree (a b c : Nat) := coveredFour a b 0 c 0 0
def coveredTwo (a : Nat) := coveredFour a 0 0 0 0 0

def positiveLabels := List.range' 1 7
private theorem tableFour :
    (positiveLabels.all fun a => positiveLabels.all fun b => positiveLabels.all fun c =>
     positiveLabels.all fun d => positiveLabels.all fun e => positiveLabels.all fun f =>
       !(18 ≤ a+b+d && 18 ≤ a+c+e && 18 ≤ b+c+f && 18 ≤ d+e+f) ||
         coveredFour a b c d e f) = true := by native_decide

private theorem tableThree :
    (positiveLabels.all fun a => positiveLabels.all fun b => positiveLabels.all fun c =>
      !(18 ≤ a+b+c) || coveredThree a b c) = true := by native_decide

private theorem tableTwo : ((List.range 8).all coveredTwo) = true := by native_decide

theorem four_cuts {a b c d e f : Nat}
    (pa : a ∈ positiveLabels) (pb : b ∈ positiveLabels) (pc : c ∈ positiveLabels)
    (pd : d ∈ positiveLabels) (pe : e ∈ positiveLabels) (pf : f ∈ positiveLabels)
    (t₁ : 18 ≤ a+b+d) (t₂ : 18 ≤ a+c+e) (t₃ : 18 ≤ b+c+f) (t₄ : 18 ≤ d+e+f) :
    ∃ w ∈ cutRows, cutAccepts (labels [a,b,c,d,e,f]) w = true := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp tableFour a pa) b pb) c pc)
      d pd) e pe) f pf
  simp [t₁,t₂,t₃,t₄,coveredFour] at t
  exact t

theorem three_cuts {a b c : Nat} (pa : a ∈ positiveLabels) (pb : b ∈ positiveLabels)
    (pc : c ∈ positiveLabels) (t₁ : 18 ≤ a+b+c) :
    ∃ w ∈ cutRows, cutAccepts (labels [a,b,0,c,0,0]) w = true := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp tableThree a pa) b pb) c pc
  simp [t₁,coveredThree,coveredFour] at t
  exact t

theorem two_cuts {a : Nat} (h : a < 8) :
    ∃ w ∈ cutRows, cutAccepts (labels [a,0,0,0,0,0]) w = true :=
  List.any_eq_true.mp (List.all_eq_true.mp tableTwo a (List.mem_range.mpr h))

def sixEdges : List (Fin 6) := [0,1,2,3,4,5]
def fourPoles : List (Fin 4) := [0,1,2,3]
def loadEdge (m : Fin 4 → Int) (i : Fin 6) :=
  m (edgeIndex i).1 * m (edgeIndex i).2
def cutLoad (m : Fin 4 → Int) (s : Nat) :=
  total sixEdges (fun i => if isCut s (edgeIndex i).1 (edgeIndex i).2 then loadEdge m i else 0)

private theorem cut_load_bound (m : Fin 4 → Int) (nn : ∀ i, 0 ≤ m i)
    (mass : m 0 + m 1 + m 2 + m 3 = 49) (s : Nat) (hs : s ∈ fourCuts) :
    cutLoad m s ≤ 600 := by
  let L := total fourPoles (fun i => if s.testBit i.val then m i else 0)
  let R := total fourPoles (fun i => if s.testBit i.val then 0 else m i)
  have eq : cutLoad m s = L*R := by
    change s ∈ ([1,2,3,4,5,6,7] : List Nat) at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change (m 0*m 1+(m 0*m 2+(m 0*m 3+(0+(0+(0+0)))))) = (m 0+(0+(0+(0+0)))) * (0+(m 1+(m 2+(m 3+0))))
      simp only [Int.mul_add,Int.add_mul,Int.mul_zero,Int.zero_mul,Int.zero_add,Int.add_zero,Int.mul_comm]
      all_goals omega
    · change (m 0*m 1+(0+(0+(m 1*m 2+(m 1*m 3+(0+0)))))) = (0+(m 1+(0+(0+0)))) * (m 0+(0+(m 2+(m 3+0))))
      simp only [Int.mul_add,Int.add_mul,Int.mul_zero,Int.zero_mul,Int.zero_add,Int.add_zero,Int.mul_comm]
      all_goals omega
    · change (0+(m 0*m 2+(m 0*m 3+(m 1*m 2+(m 1*m 3+(0+0)))))) = (m 0+(m 1+(0+(0+0)))) * (0+(0+(m 2+(m 3+0))))
      simp only [Int.mul_add,Int.add_mul,Int.mul_zero,Int.zero_mul,Int.zero_add,Int.add_zero,Int.mul_comm]
      all_goals omega
    · change (0+(m 0*m 2+(0+(m 1*m 2+(0+(m 2*m 3+0)))))) = (0+(0+(m 2+(0+0)))) * (m 0+(m 1+(0+(m 3+0))))
      simp only [Int.mul_add,Int.add_mul,Int.mul_zero,Int.zero_mul,Int.zero_add,Int.add_zero,Int.mul_comm]
      all_goals omega
    · change (m 0*m 1+(0+(m 0*m 3+(m 1*m 2+(0+(m 2*m 3+0)))))) = (m 0+(0+(m 2+(0+0)))) * (0+(m 1+(0+(m 3+0))))
      simp only [Int.mul_add,Int.add_mul,Int.mul_zero,Int.zero_mul,Int.zero_add,Int.add_zero,Int.mul_comm]
      all_goals omega
    · change (m 0*m 1+(m 0*m 2+(0+(0+(m 1*m 3+(m 2*m 3+0)))))) = (0+(m 1+(m 2+(0+0)))) * (m 0+(0+(0+(m 3+0))))
      simp only [Int.mul_add,Int.add_mul,Int.mul_zero,Int.zero_mul,Int.zero_add,Int.add_zero,Int.mul_comm]
      all_goals omega
    · change (0+(0+(m 0*m 3+(0+(m 1*m 3+(m 2*m 3+0)))))) = (m 0+(m 1+(m 2+(0+0)))) * (0+(0+(0+(m 3+0))))
      simp only [Int.mul_add,Int.add_mul,Int.mul_zero,Int.zero_mul,Int.zero_add,Int.add_zero,Int.mul_comm]
      all_goals omega
  have non (g : Fin 4 → Int) (ng : ∀ i, 0 ≤ g i) : 0 ≤ total fourPoles g := by
    change 0 ≤ g 0 + (g 1 + (g 2 + (g 3 + 0)))
    have a := ng 0
    have b := ng 1
    have c := ng 2
    have d := ng 3
    omega
  have nl : 0 ≤ L := non _ (by intro i; split; exact nn i; decide)
  have nr : 0 ≤ R := non _ (by intro i; split; decide; exact nn i)
  have sum : L + R = 49 := by
    dsimp only [L,R]
    rw [←Trace.add]
    have id (i : Fin 4) : (if s.testBit i.val then m i else 0) +
        (if s.testBit i.val then 0 else m i) = m i := by split <;> simp
    simp only [id]
    change m 0 + (m 1 + (m 2 + (m 3 + 0))) = _
    omega
  have test : ∀ x : Fin 50, (x.val : Int) * (49 - (x.val : Int)) ≤ 600 := by native_decide
  have h := test ⟨L.toNat,by omega⟩
  simp only [Int.toNat_of_nonneg nl] at h
  rw [eq,show R = 49-L by omega]
  exact h

theorem cut_mixture_bound (k : Fin 6 → Nat) (m : Fin 4 → Int)
    (nn : ∀ i, 0 ≤ m i) (mass : m 0 + m 1 + m 2 + m 3 = 49)
    {w : Six.Row} (cert : cutAccepts k w) :
    2 * total sixEdges (fun i => residualCount (k i) * loadEdge m i) ≤
      1200 * (residualCap : Int) := by
  obtain ⟨h,cc,cap⟩ := (by simpa only [cutAccepts,Bool.and_eq_true,decide_eq_true_eq] using cert :
    (∀ i : Fin 6, w[i.val]! = (k i : Int) ∧ 2*residualCount (k i) ≤ cutCovers w i) ∧
      (∀ s : Fin 7, 0 ≤ cutCoefficient w (s.val+1)) ∧
        total fourCuts (cutCoefficient w) ≤ 2*(residualCap : Int))
  have mono {α : Type} (s : List α) {a b : α → Int}
      (h : ∀ i ∈ s, a i ≤ b i) : total s a ≤ total s b := by
    induction s with
    | nil => exact Int.le_refl _
    | cons i l ih =>
      exact Int.add_le_add (h i (by simp)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
  have point (i : Fin 6) :
      2 * (residualCount (k i) * loadEdge m i) ≤
        total fourCuts (fun s => cutCoefficient w s *
          if isCut s (edgeIndex i).1 (edgeIndex i).2 then loadEdge m i else 0) := by
    have h := Int.mul_le_mul_of_nonneg_right (h i).2 (Int.mul_nonneg (nn (edgeIndex i).1) (nn (edgeIndex i).2))
    change (2 * residualCount (k i))*loadEdge m i ≤ cutCovers w i*loadEdge m i at h
    simp only [cutCovers,Trace.mul,Int.mul_assoc] at h
    have eq (s : Nat) : (if isCut s (edgeIndex i).1 (edgeIndex i).2 then cutCoefficient w s else 0) *
        loadEdge m i = cutCoefficient w s *
          if isCut s (edgeIndex i).1 (edgeIndex i).2 then loadEdge m i else 0 := by
      split <;> simp
    simpa only [eq] using h
  have b := mono sixEdges (fun i _ => point i)
  rw [←Trace.lmul,Trace.swap] at b
  have eq (s : Nat) :
      total sixEdges (fun i => cutCoefficient w s *
        if isCut s (edgeIndex i).1 (edgeIndex i).2 then loadEdge m i else 0) =
      cutCoefficient w s * cutLoad m s := by rw [←Trace.lmul]; rfl
  simp only [eq] at b
  have u := mono fourCuts (fun s hs => show cutCoefficient w s * cutLoad m s ≤
      cutCoefficient w s * 600 from
    Int.mul_le_mul_of_nonneg_left (cut_load_bound m nn mass s hs)
      (by have sm : 0 < s ∧ s ≤ 7 := by simp [fourCuts] at hs; omega
          have q := cc ⟨s-1,by omega⟩
          change 0 ≤ cutCoefficient w (s-1+1) at q
          rw [show s-1+1=s by omega] at q
          exact q))
  rw [←Trace.mul] at u
  exact Int.le_trans b (Int.le_trans u (by omega))

end K23.DegreeEight
