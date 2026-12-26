import K23Relabel
import K23BinarySplits

/-! Encoding the two triple blocks of a normalized pair by eight counts. -/
namespace K23.TripleBlocks

open BinarySplits (V Colouring)
variable {t : Nat}

structure Quad (t : Nat) where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

def Quad.valid (u : Quad t) : Prop :=
  u.a + u.b ≤ t ∧ u.c + u.d ≤ t ∧ u.a + u.c ≤ t ∧ u.b + u.d ≤ t ∧
  t ≤ u.a + u.b + u.c + u.d

instance (u : Quad t) : Decidable u.valid := by unfold Quad.valid; infer_instance

def quads (t : Nat) : List (Quad t) :=
  ((List.range (t+1)).flatMap fun a => (List.range (t+1)).flatMap fun b =>
    (List.range (t+1)).flatMap fun c => (List.range (t+1)).map fun d => (Quad.mk a b c d : Quad t)).filter
      (fun u => decide u.valid)

def Quad.trace (u : Quad t) := u.a + u.d + (u.a + u.b + u.c + u.d - t)

def Quad.block (u : Quad t) : Nat → Nat → Nat
  | 0, 0 => u.a
  | 0, 1 => u.b
  | 0, _ => t - u.a - u.b
  | 1, 0 => u.c
  | 1, 1 => u.d
  | 1, _ => t - u.c - u.d
  | _, 0 => t - u.a - u.c
  | _, 1 => t - u.b - u.d
  | _, _ => u.a + u.b + u.c + u.d - t

def blockPair (u v : Quad t) (i j : Colour) : Nat :=
  if i.val < 3 then
    if j.val < 3 then u.block i.val j.val else 0
  else if j.val < 3 then 0 else v.block (i.val-3) (j.val-3)

theorem Quad.mem {u : Quad t} (h : u.valid) : u ∈ quads t := by
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true h⟩
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  unfold Quad.valid at h
  exact ⟨u.a,by omega,u.b,by omega,u.c,by omega,u.d,by omega,rfl⟩

private theorem sum6 (g : Colour → Nat) :
    sumSix g = g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + 0))))) := by rfl

private theorem cross {f : V t → V t → Colour} {x y : V t} (tw : Cut.Twins f 7 x y)
    (i j : Colour) (h : Cut.side 7 i ≠ Cut.side 7 j) : comparison f x y i j = 0 := by
  have ne : i ≠ j := by intro e; exact h (congrArg (Cut.side 7) e)
  have none : ¬0 < rawCount f x y i j := by
    rw [rawCount_pos]
    rintro ⟨z,xz,yz,rfl,rfl⟩
    exact h (tw z xz yz)
  simp [comparison,ne,Nat.eq_zero_of_not_pos none]

private theorem colours : ∀ i : Colour, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide

private theorem triple {a b c d e f g h i : Nat}
    (r0 : a + (b + c) = t) (r1 : d + (e + f) = t) (r2 : g + (h + i) = t)
    (c0 : a + (d + g) = t) (c1 : b + (e + h) = t) :
    Quad.mk a b d e ∈ quads t ∧
    c = t-a-b ∧ f = t-d-e ∧ g = t-a-d ∧ h = t-b-e ∧ i = a+b+d+e-t := by
  constructor
  · apply Quad.mem
    simp only [Quad.valid]
    omega
  omega

private theorem matrix_cover (M : Colour → Colour → Nat)
    (rows : ∀ i, sumSix (M i) = t)
    (cols : ∀ j, sumSix (fun i => M i j) = t)
    (empty : ∀ i j, Cut.side 7 i ≠ Cut.side 7 j → M i j = 0) :
    ∃ u ∈ quads t, ∃ v ∈ quads t, M = blockPair u v := by
  have z03 := empty 0 3 (by decide)
  have z04 := empty 0 4 (by decide)
  have z05 := empty 0 5 (by decide)
  have z13 := empty 1 3 (by decide)
  have zt := empty 1 4 (by decide)
  have z15 := empty 1 5 (by decide)
  have z23 := empty 2 3 (by decide)
  have z24 := empty 2 4 (by decide)
  have z25 := empty 2 5 (by decide)
  have z30 := empty 3 0 (by decide)
  have z31 := empty 3 1 (by decide)
  have z32 := empty 3 2 (by decide)
  have z40 := empty 4 0 (by decide)
  have z41 := empty 4 1 (by decide)
  have z42 := empty 4 2 (by decide)
  have z50 := empty 5 0 (by decide)
  have z51 := empty 5 1 (by decide)
  have z52 := empty 5 2 (by decide)
  have r0 := rows 0
  have r1 := rows 1
  have r2 := rows 2
  have r3 := rows 3
  have r4 := rows 4
  have r5 := rows 5
  have c0 := cols 0
  have c1 := cols 1
  have c3 := cols 3
  have c4 := cols 4
  simp only [sum6, z03, z04, z05, z13, zt, z15, z23, z24, z25, z30, z31, z32, z40, z41, z42, z50, z51, z52,
    Nat.zero_add, Nat.add_zero] at r0 r1 r2 r3 r4 r5 c0 c1 c3 c4
  obtain ⟨hu,e02,e12,e20,e21,e22⟩ := triple r0 r1 r2 c0 c1
  obtain ⟨hv,e35,e45,e53,e54,e55⟩ := triple r3 r4 r5 c3 c4
  refine ⟨_,hu,_,hv,?_⟩
  funext i j
  rcases colours i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases colours j with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | exact e02 | exact e12 | exact e20 | exact e21 | exact e22
          | exact e35 | exact e45 | exact e53 | exact e54 | exact e55 | exact empty _ _ (by decide)

theorem blocks_cover {f : Colouring t} (hf : Balanced (6*t+1) t f) {x y : V t} (xy : x ≠ y)
    (tw : Cut.Twins f 7 x y) :
    ∃ u ∈ quads t, ∃ v ∈ quads t, comparison f x y = blockPair u v :=
  matrix_cover _ (comparison_row f x y xy hf) (comparison_col f x y xy hf) (cross tw)

end K23.TripleBlocks
