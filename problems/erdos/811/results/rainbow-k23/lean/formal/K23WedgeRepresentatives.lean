import K23Wedge

namespace K23.Wedge
open Triangle

private def code (t : Cols) : Nat := 36*t.1.val + 6*t.2.1.val + t.2.2.val
private def decode (j : Int) : Cols :=
  (⟨(j.toNat/36)%6,by omega⟩,⟨(j.toNat/6)%6,by omega⟩,⟨j.toNat%6,by omega⟩)

def representatives : List Branch :=
  (Six.parse (include_str "../certificates/k23_wedge_representatives.txt")).map fun row =>
    let ls := row.toList
    ((ls.takeWhile (· ≥ 0)).map decode, ((ls.dropWhile (· ≥ 0)).drop 1).map decode)

def canonical (d : Branch) : Branch :=
  (d.1.mergeSort (fun a b => code a ≤ code b), d.2.mergeSort (fun a b => code a ≤ code b))

def actionMap (a : Array Nat) (i : Colour) : Colour :=
  ⟨a[i.val]! % 6, Nat.mod_lt _ (by decide)⟩

def moveBranch (p : Colour → Colour) (s : Bool) (d : Branch) : Branch :=
  (d.1.map (fun (a,b,c) => if s then (p a,p c,p b) else (p a,p b,p c)),
   d.2.map (fun (c,b,a) => if s then (p c,p a,p b) else (p c,p b,p a)))

private instance (p : Colour → Colour) : Decidable (inj p) := by unfold inj; infer_instance
private instance (p : Colour → Colour) : Decidable (onto p) := by unfold onto; infer_instance

private theorem representativeCover : representatives.length = 59 ∧
    (branches.all fun d => Six.actions.any fun (a,s) =>
       let p := actionMap a
       decide (inj p) && decide (onto p) &&
       representatives.contains (canonical (moveBranch p s d))) = true := by
  native_decide

private theorem move_realized {n t : Nat} {f : Fin n → Fin n → Colour}
    (hf : Balanced n t f) {x y z} {d : Branch} (rd : realized f x y z d)
    (p : Colour → Colour) (s : Bool) :
    realized (recolour f p) x (if s then z else y) (if s then y else z) (moveBranch p s d) := by
  cases s
  · exact ⟨fun u xu yu zu => List.mem_map.mpr ⟨_,rd.1 u xu yu zu,rfl⟩,
      List.mem_map.mpr ⟨_,rd.2,rfl⟩⟩
  · refine ⟨fun u xu zu yu => List.mem_map.mpr ⟨_,rd.1 u xu yu zu,rfl⟩,
      List.mem_map.mpr ⟨_,rd.2,?_⟩⟩
    simp only [if_true,recolour,hf.1 y z]

theorem certify_on_representatives (check : Branch → Bool)
    (ok : representatives.all check = true) {n t} {f : Fin n → Fin n → Colour}
    (hf : Balanced n t f) {x y z} {d : Branch} (hd : d ∈ branches) (rd : realized f x y z d) :
    ∃ (p : Colour → Colour) (swap : Bool) (e : Branch),
      inj p ∧ onto p ∧ realized (recolour f p) x (if swap then z else y) (if swap then y else z) e ∧
      check e = true := by
  obtain ⟨⟨a,s⟩,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp representativeCover.2 d hd)
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  let p := actionMap a
  let e := canonical (moveBranch p s d)
  have rd' := move_realized hf rd p s
  exact ⟨p,s,e,h.1.1,h.1.2,
    ⟨fun u xu yu zu => List.mem_mergeSort.mpr (rd'.1 u xu yu zu),List.mem_mergeSort.mpr rd'.2⟩,
    List.all_eq_true.mp ok e h.2⟩

end K23.Wedge
