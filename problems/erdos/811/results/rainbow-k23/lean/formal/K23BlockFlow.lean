import K23FiniteTables
import K23SkewBarrier

namespace K23.TripleBlocks
open GeneralCycles Helly
variable {t : Nat}

def Quad.mag (u : Quad t) := DegreeSix.skew u.b u.c

def Quad.flip (u : Quad t) : Quad t := ⟨u.a,u.c,u.b,u.d⟩

theorem Quad.flip_valid {u : Quad t} (h : u.valid) : u.flip.valid := by
  simp only [Quad.valid,Quad.flip] at *
  omega

@[simp] theorem Quad.flip_mag (u : Quad t) : u.flip.mag = u.mag := by
  simp [Quad.mag,Quad.flip,DegreeSix.skew,Nat.add_comm]

@[simp] theorem Quad.flip_trace (u : Quad t) : u.flip.trace = u.trace := by
  unfold Quad.flip Quad.trace
  simp only
  omega

private theorem colours : ∀ i : Colour, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide

theorem flip_pair (u v : Quad t) :
    blockPair u.flip v.flip = fun i j => blockPair u v j i := by
  have last (x : Quad t) : x.a+x.c+x.b+x.d-t = x.a+x.b+x.c+x.d-t := by omega
  funext i j
  rcases colours i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases colours j with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact last u | exact last v

theorem Quad.sizes {u : Quad t} (h : u.valid) : u.mag ≤ t := by
  unfold Quad.valid at h
  unfold Quad.mag DegreeSix.skew
  omega

def directed (t k s a b : Nat) (hit : Bool) : Prop :=
  (a ≤ b ∧ hit = false) ∨ (hit = true ∧ a = b+s ∧ t+s ≤ 2*a+k)

private theorem sides {u : Quad t} (h : u.valid) {k : Nat} (le : u.trace ≤ k) :
    directed t k u.mag (u.block 0 1) (u.block 1 0) (decide (u.c ≤ u.b)) ∧
    directed t k u.mag (u.block 1 2) (u.block 2 1) (decide (u.c ≤ u.b)) ∧
    directed t k u.mag (u.block 2 0) (u.block 0 2) (decide (u.c ≤ u.b)) ∧
    directed t k u.mag (u.block 1 0) (u.block 0 1) (decide (u.b < u.c)) ∧
    directed t k u.mag (u.block 2 1) (u.block 1 2) (decide (u.b < u.c)) ∧
    directed t k u.mag (u.block 0 2) (u.block 2 0) (decide (u.b < u.c)) := by
  simp only [Quad.valid,Quad.trace,Quad.block,Quad.mag,DegreeSix.skew,directed,
    decide_eq_true_eq,decide_eq_false_iff_not] at *
  by_cases e : u.c ≤ u.b <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

def Flow (t k s r : Nat) (M : Table) : Prop :=
  ∃ A ∈ DegreeSix.triples, ∃ B ∈ DegreeSix.triples,
    ∀ i j, (directed t k s (M i j) (M j i) (arc A i j) ∧ arc B i j = false) ∨
      (directed t k r (M i j) (M j i) (arc B i j) ∧ arc A i j = false)

private theorem dir_eq (t k s a b : Nat) (x y : Bool) (h : x=y)
    (d : directed t k s a b x) : directed t k s a b y := h ▸ d

set_option maxHeartbeats 1200000 in
theorem flow {u v : Quad t} (hu : u.valid) (hv : v.valid) :
    Flow t (u.trace+v.trace) u.mag v.mag (blockPair u v) := by
  let A : Tri := if u.c ≤ u.b then (0,1,2) else (0,2,1)
  let B : Tri := if v.c ≤ v.b then (3,4,5) else (3,5,4)
  refine ⟨A,by unfold A; split <;> decide,B,by unfold B; split <;> decide,?_⟩
  obtain ⟨u1,u2,u3,u4,u5,u6⟩ := sides hu (Nat.le_add_right u.trace v.trace)
  obtain ⟨v1,v2,v3,v4,v5,v6⟩ := sides hv (Nat.le_add_left v.trace u.trace)
  intro i j
  rcases colours i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases colours j with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first
    | exact Or.inl ⟨Or.inl ⟨Nat.le_refl _,by unfold A; split <;> rfl⟩,by unfold B; split <;> rfl⟩
    | refine Or.inl ⟨dir_eq _ _ _ _ _ _ _ ?_ u1,by unfold B; split <;> rfl⟩
    | refine Or.inl ⟨dir_eq _ _ _ _ _ _ _ ?_ u2,by unfold B; split <;> rfl⟩
    | refine Or.inl ⟨dir_eq _ _ _ _ _ _ _ ?_ u3,by unfold B; split <;> rfl⟩
    | refine Or.inl ⟨dir_eq _ _ _ _ _ _ _ ?_ u4,by unfold B; split <;> rfl⟩
    | refine Or.inl ⟨dir_eq _ _ _ _ _ _ _ ?_ u5,by unfold B; split <;> rfl⟩
    | refine Or.inl ⟨dir_eq _ _ _ _ _ _ _ ?_ u6,by unfold B; split <;> rfl⟩
    | refine Or.inr ⟨dir_eq _ _ _ _ _ _ _ ?_ v1,by unfold A; split <;> rfl⟩
    | refine Or.inr ⟨dir_eq _ _ _ _ _ _ _ ?_ v2,by unfold A; split <;> rfl⟩
    | refine Or.inr ⟨dir_eq _ _ _ _ _ _ _ ?_ v3,by unfold A; split <;> rfl⟩
    | refine Or.inr ⟨dir_eq _ _ _ _ _ _ _ ?_ v4,by unfold A; split <;> rfl⟩
    | refine Or.inr ⟨dir_eq _ _ _ _ _ _ _ ?_ v5,by unfold A; split <;> rfl⟩
    | refine Or.inr ⟨dir_eq _ _ _ _ _ _ _ ?_ v6,by unfold A; split <;> rfl⟩
  all_goals
    first | unfold A | unfold B
    split <;> apply Bool.eq_iff_iff.mpr <;> simp [arc] <;> omega

end K23.TripleBlocks
