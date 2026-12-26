import K23Support

/-! Complementary ordinary columns would realise a rainbow copy with the
two column vertices as poles. -/
namespace K23.Triangle

abbrev Cols := Colour × Colour × Colour

def covers (v : Cols) (i : Colour) : Bool :=
  i == v.1 || i == v.2.1 || i == v.2.2

def complementary (v w : Cols) : Bool :=
  decide (∀ i : Colour, covers v i || covers w i)

private theorem notSelf (v : Cols) : complementary v v = false := by
  rcases v with ⟨a,b,c⟩
  revert a b c
  decide +kernel

theorem noComplement {n t : Nat} (f : Fin n → Fin n → Colour) (hf : Balanced n t f)
    (avoid : ¬ Rainbow f) (x y z u v : Fin n)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (xu : x ≠ u) (yu : y ≠ u) (zu : z ≠ u)
    (xv : x ≠ v) (yv : y ≠ v) (zv : z ≠ v) :
    complementary (f x u, f y u, f z u) (f x v, f y v, f z v) = false := by
  by_cases uv : u = v
  · subst v
    exact notSelf _
  unfold complementary
  apply decide_eq_false
  intro all
  apply avoid
  refine ⟨u,v,x,y,z,?_,?_⟩
  · simp [uv,Ne.symm xu,Ne.symm yu,Ne.symm zu,Ne.symm xv,Ne.symm yv,Ne.symm zv,xy,xz,yz]
  · intro i
    specialize all i
    rw [hf.1 u x,hf.1 v x,hf.1 u y,hf.1 v y,hf.1 u z,hf.1 v z]
    simpa [covers,or_assoc,or_left_comm,or_comm] using all

end K23.Triangle
