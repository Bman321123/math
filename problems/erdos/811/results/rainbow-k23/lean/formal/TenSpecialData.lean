import EightEndpointData

/-! Exact certificates excluding incident special edges on different splits. -/
namespace K23.TenSpecial
open Wedge Triangle

def point (i : Colour) : Wedge.Matrix :=
  fun a b => if (a = 0 ∧ b = i) ∨ (a = 5 ∧ b = 5) then 1 else 0

def pointRow (i : Colour) : Six.Row :=
  if i = 2 then #[0,1,0,0,0,0,0,-1,-1,0,0,0,0,0,1,0,0,0,1]
  else #[0,1,0,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0]

def pointGood (d : Branch) (i : Colour) : Bool :=
  decide (mass (pointRow i) = 1) &&
    dual d (pointRow i) (point i) (fun _ _ => 0) (fun _ _ => 0) (-1)

def jointGood (d : Branch) (w : Six.Row) : Bool :=
  let a := w[18]!
  decide (mass (EightEndpoint.pack w) = a ∧ w[19]! = a ∧ 0 < a) &&
    dual d (EightEndpoint.pack w) (diag a) (diag a) (fun _ _ => 0) 0

def check (d : Branch) : Bool :=
  EightEndpoint.bias d false || EightEndpoint.bias d true ||
    EightEndpoint.biasRows.any (jointGood d) ||
    ([1,2] : List Colour).any (pointGood d)

private def actionMap (a : Array Nat) (i : Colour) : Colour :=
  ⟨a[i.val]! % 6, Nat.mod_lt _ (by decide)⟩
private def moved (p : Colour → Colour) (s : Bool) (d : Branch) : Branch :=
  (d.1.map (fun (a,b,c) => if s then (p a,p c,p b) else (p a,p b,p c)),
   d.2.map (fun (c,b,a) => if s then (p c,p a,p b) else (p c,p b,p a)))

private instance (p : Colour → Colour) : Decidable (inj p) := by
  unfold inj
  infer_instance
private instance (p : Colour → Colour) : Decidable (onto p) := by
  unfold onto
  infer_instance

private theorem orbit_test : (branches.all fun d =>
    Six.actions.any fun (a,s) =>
      let p := actionMap a
      decide (inj p) && decide (onto p) &&
      sends p (if s then 25 else 7) 7 &&
      sends p (if s then 7 else 25) 25 &&
      check (moved p s d)) = true := by
  native_decide

private theorem move_realized {n t : Nat} {f : Fin n → Fin n → Colour}
    (hf : Balanced n t f) {x y z} {d : Branch} (rd : realized f x y z d)
    (p : Colour → Colour) (s : Bool) :
    realized (recolour f p) x (if s then z else y) (if s then y else z) (moved p s d) := by
  cases s
  · exact ⟨fun u xu yu zu => List.mem_map.mpr ⟨_,rd.1 u xu yu zu,rfl⟩,
      List.mem_map.mpr ⟨_,rd.2,rfl⟩⟩
  · refine ⟨fun u xu zu yu => List.mem_map.mpr ⟨_,rd.1 u xu yu zu,rfl⟩,
      List.mem_map.mpr ⟨_,rd.2,?_⟩⟩
    simp only [if_true, recolour, hf.1 y z]

theorem certified_orbit {n t : Nat} {f : Fin n → Fin n → Colour}
    (hf : Balanced n t f) {x y z} {d : Branch} (hd : d ∈ branches) (rd : realized f x y z d) :
    ∃ (p : Colour → Colour) (swap : Bool) (e : Branch),
      inj p ∧ onto p ∧
      sends p (if swap then 25 else 7) 7 ∧ sends p (if swap then 7 else 25) 25 ∧
      realized (recolour f p) x (if swap then z else y) (if swap then y else z) e ∧
      check e = true := by
  obtain ⟨⟨a,s⟩,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp orbit_test d hd)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨actionMap a,s,moved (actionMap a) s d,h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,
    move_realized hf rd _ _,h.2⟩

end K23.TenSpecial
