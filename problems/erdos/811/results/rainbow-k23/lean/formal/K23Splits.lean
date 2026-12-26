import K23Support

/-! The low-pair split lemma. A finite support test supplies a Hall obstruction
    unless there is a matching or a split into two triples. -/
namespace K23
namespace Cut

abbrev Rel := Colour → Colour → Bool
abbrev Side := Colour → Bool

def card (U : Side) := sumSix fun i => if U i then 1 else 0

def isolated (E : Rel) (S : Side) : Side :=
  fun i => !S i && decide (∀ j : Colour, E i j → S j)

def side (s : Fin 64) : Side := fun i => s.val.testBit i.val

def split (E : Rel) (S : Side) : Prop :=
  card S = 3 ∧ ∀ i j, E i j → S i = S j

instance (E : Rel) (S : Side) : Decidable (split E S) := by unfold split; infer_instance

abbrev Picks := Colour × Colour × Colour × Colour × Colour × Colour

def picks : List Picks := [
  (0, 1, 2, 3, 4, 5),
  (0, 1, 2, 4, 3, 5),
  (0, 1, 2, 5, 3, 4),
  (0, 2, 1, 3, 4, 5),
  (0, 2, 1, 4, 3, 5),
  (0, 2, 1, 5, 3, 4),
  (0, 3, 1, 2, 4, 5),
  (0, 3, 1, 4, 2, 5),
  (0, 3, 1, 5, 2, 4),
  (0, 4, 1, 2, 3, 5),
  (0, 4, 1, 3, 2, 5),
  (0, 4, 1, 5, 2, 3),
  (0, 5, 1, 2, 3, 4),
  (0, 5, 1, 3, 2, 4),
  (0, 5, 1, 4, 2, 3)]

def matchTest (E : Rel) (p : Picks) : Bool :=
  let (a,b,c,d,e,f) := p
  E a b && E c d && E e f && decide ([a,b,c,d,e,f].Nodup ∧
    ∀ i : Colour, i ∈ [a,b,c,d,e,f])

def check (E : Rel) : Bool :=
  picks.any (matchTest E) ||
  (List.finRange 64).any (fun s => decide (split E (side s))) ||
  (List.finRange 64).any (fun s => card (side s) < card (isolated E (side s)))

def table (a b c d e f g h i j k l m n o : Bool) : Rel :=
  fun x y => #[#[false,a,b,c,d,e], #[a,false,f,g,h,i], #[b,f,false,j,k,l],
               #[c,g,j,false,m,n], #[d,h,k,m,false,o], #[e,i,l,n,o,false]][x.val]![y.val]!

theorem allTables : ∀ a b c d e f g h i j k l m n o,
    check (table a b c d e f g h i j k l m n o) = true := by native_decide

theorem exhaustive (E : Rel) (refl : ∀ i, E i i = false) (sym : ∀ i j, E i j = E j i) :
    check E = true := by
  have eq : E = table (E 0 1) (E 0 2) (E 0 3) (E 0 4) (E 0 5) (E 1 2) (E 1 3)
      (E 1 4) (E 1 5) (E 2 3) (E 2 4) (E 2 5) (E 3 4) (E 3 5) (E 4 5) := by
    funext x y
    match x,y with
    | 0, 0 => exact refl 0
    | 0, 1 => rfl
    | 0, 2 => rfl
    | 0, 3 => rfl
    | 0, 4 => rfl
    | 0, 5 => rfl
    | 1, 0 => exact sym 1 0
    | 1, 1 => exact refl 1
    | 1, 2 => rfl
    | 1, 3 => rfl
    | 1, 4 => rfl
    | 1, 5 => rfl
    | 2, 0 => exact sym 2 0
    | 2, 1 => exact sym 2 1
    | 2, 2 => exact refl 2
    | 2, 3 => rfl
    | 2, 4 => rfl
    | 2, 5 => rfl
    | 3, 0 => exact sym 3 0
    | 3, 1 => exact sym 3 1
    | 3, 2 => exact sym 3 2
    | 3, 3 => exact refl 3
    | 3, 4 => rfl
    | 3, 5 => rfl
    | 4, 0 => exact sym 4 0
    | 4, 1 => exact sym 4 1
    | 4, 2 => exact sym 4 2
    | 4, 3 => exact sym 4 3
    | 4, 4 => exact refl 4
    | 4, 5 => rfl
    | 5, 0 => exact sym 5 0
    | 5, 1 => exact sym 5 1
    | 5, 2 => exact sym 5 2
    | 5, 3 => exact sym 5 3
    | 5, 4 => exact sym 5 4
    | 5, 5 => exact refl 5
  rw [eq]
  apply allTables
end Cut
end K23
