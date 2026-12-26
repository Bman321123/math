import K23EndpointOrbit
import K23FixedSound

/-! Exact integer checks for the degree-eight endpoint certificates. -/
namespace K23.EightEndpoint
open Wedge Triangle Trace

def rawRows := Six.parse (include_str "../certificates/k23_eight_weights.txt")
def envelopeRows :=
  Six.parse (include_str "../certificates/k23_envelope_weights.txt") ++
    Six.parse (include_str "../certificates/k23_extra_weights.txt")
def biasRows := Six.parse (include_str "../certificates/k23_bias_weights.txt")

def pack (w : Six.Row) : Six.Row := #[0] ++ w.extract 0 18
def rawU (w : Six.Row) : Wedge.Matrix := diag w[19]!
def rawV (w : Six.Row) : Wedge.Matrix := diag w[20]!
def rawW (w : Six.Row) : Wedge.Matrix :=
  fun a b => dotMatrix w a b + diag (30*Six.D-w[21]!) a b

def rawH (w : Six.Row) (i : Cols) : Int := w[18]! + dotMatrix w i.1 i.1
def rawPenaltyAt (v : Int) : Int :=
  ([0,1,2,3,4,5,6,7,8] : List Int).foldl (fun m a => max m (a*v-a*a*Six.D)) 0
def rawPenalty (w : Six.Row) : Int :=
  pairs palette fun a b => rawPenaltyAt (dotMatrix w a b)

def rawGood (d : Branch) (i : Cols) (j target : Int) (w : Six.Row) : Bool :=
  decide (w.size = 58 ∧ 0 ≤ w[19]! ∧ 0 ≤ w[20]! ∧ 0 ≤ w[21]! ∧
    (j = 6 → w[21]! ≤ 22*Six.D)) &&
  dual (d.1,[i]) (pack w) (rawU w) (rawV w) (rawW w) (rawH w i) &&
  decide (369*Six.D+64*target ≤
    8*mass (pack w)+w[18]!+8*w[21]!-j*(w[19]!+w[20]!)-rawPenalty w)

def raw (d : Branch) (j target : Int) : Bool :=
  d.2.all fun i => rawRows.any (rawGood d i j target)

def envelopeU (w : Six.Row) : Wedge.Matrix := diag w[18]!
def envelopeV (w : Six.Row) : Wedge.Matrix := diag w[19]!
def envelopeW (w : Six.Row) : Wedge.Matrix :=
  fun a b => 2*dotMatrix w a b + diag (13*Six.D/4-w[20]!+w[21]!) a b

def envelopeH (w : Six.Row) (i : Cols) : Int :=
  let (c,b,a) := i
  envelopeU w a a + envelopeU w b c + envelopeV w b b + envelopeV w a c +
    envelopeW w c c + envelopeW w a b - lost (pack w) a b c

def squares (w : Six.Row) : Int := pairs palette fun a b => dotMatrix w a b * dotMatrix w a b

def envelopeGood (d : Branch) (i : Cols) (j target : Int) (w : Six.Row) : Bool :=
  decide (w.size = 58 ∧ 0 ≤ w[18]! ∧ 0 ≤ w[19]! ∧ 0 ≤ w[20]! ∧ 0 ≤ w[21]! ∧
    2*w[20]! ≤ 5*Six.D) &&
  dual (d.1,[i]) (pack w) (envelopeU w) (envelopeV w) (envelopeW w) (envelopeH w i) &&
  decide (8*Six.D*target ≤
    8*Six.D*(mass (pack w)+w[20]!-2*w[21]!)-8*squares w-44*Six.D*Six.D +
      Six.D*(envelopeH w i-j*(w[18]!+w[19]!)))

def envelope (d : Branch) (j target : Int) : Bool :=
  d.2.all fun i => envelopeRows.any (envelopeGood d i j target)

def biasArc (a b i j : Colour) (s : Int) : Int :=
  (if a=i ∧ b=j then s else 0) - if a=j ∧ b=i then s else 0
def biasU (w : Six.Row) : Wedge.Matrix := fun a b =>
  diag w[18]! a b + biasArc a b 1 2 w[20]! + biasArc a b 3 4 w[21]!
def biasV (w : Six.Row) : Wedge.Matrix := fun a b =>
  diag w[19]! a b + biasArc a b 1 2 w[22]! + biasArc a b 3 4 w[23]!

def biasGood (d : Branch) (right : Bool) (w : Six.Row) : Bool :=
  decide (w.size = 24 ∧ mass (pack w) = w[18]!+w[19]! ∧
    0 ≤ w[18]! ∧ 0 ≤ w[19]! ∧
    (if right then w[20]! = 0 ∧ w[21]! = 0 ∧ 0 < w[19]! ∧
      w[22]!.natAbs + w[23]!.natAbs ≤ w[19]!.toNat
    else w[22]! = 0 ∧ w[23]! = 0 ∧ 0 < w[18]! ∧
      w[20]!.natAbs + w[21]!.natAbs ≤ w[18]!.toNat)) &&
  dual d (pack w) (biasU w) (biasV w) (fun _ _ => 0) (-(w[18]!+w[19]!))

def bias (d : Branch) (right : Bool) := biasRows.any (biasGood d right)

def targets : List (Int × Int) :=
  [(1,1875000),(2,1374000),(3,1160000),(4,980000),(5,800000),(6,590000)]
def check (d : Branch) : Bool :=
  (targets.all fun (j,p) => envelope d j p || raw d j p) &&
  (raw d 4 1820000 || (bias d false && bias d true))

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
    Six.actions.any fun (a,s) => decide (inj (actionMap a)) &&
      decide (onto (actionMap a)) && check (moved (actionMap a) s d)) = true := by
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
      realized (recolour f p) x (if swap then z else y) (if swap then y else z) e ∧
      check e = true := by
  obtain ⟨⟨a,s⟩,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp orbit_test d hd)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨actionMap a,s,moved (actionMap a) s d,h.1.1,h.1.2,move_realized hf rd _ _,h.2⟩

theorem realized_single {n : Nat} {f : Fin n → Fin n → Colour} {x y z} {d : Branch}
    (rd : realized f x y z d) :
    realized f x y z (d.1,[(f y z, f x z, f x y)]) := by
  exact ⟨rd.1,by simp⟩

end K23.EightEndpoint
