import K23PoleCertificates
import K23TriangleNormalize

namespace K23.Five
open Cut Trace

abbrev Labels := List Nat
abbrev Edge := Nat × Nat

def vertices (m : Nat) := List.range m
def edges (m : Nat) : List Edge :=
  (vertices m).flatMap fun i => ((vertices m).filter (i < ·)).map fun j => (i,j)

def index (m i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  a * (2*m-a-1)/2 + (b-a-1)

def label (m : Nat) (w : Labels) (i j : Nat) : Triangle.Mask :=
  ⟨(w[index m i j]?.getD 0) % 64,by omega⟩

def same (m : Nat) (w : Labels) (i j : Nat) (a b : Colour) :=
  side (label m w i j) a == side (label m w i j) b

def partialOrdinary (m : Nat) (w : Labels) (l : List Colour) :=
  (edges m).all fun (i,j) => match l[i]?, l[j]? with
    | some a,some b => same m w i j a b
    | _,_ => true

def partialInternal (m : Nat) (w : Labels) (l : List Colour) :=
  (edges m).all fun (i,j) => (vertices m).all fun h =>
    if i = h ∨ j = h then true else
    match l[index m i h]?,l[index m j h]? with
    | some a,some b => same m w i j a b
    | _,_ => true

def enumerate (good : List Colour → Bool) : Nat → List Colour → List (List Colour)
  | 0,l => [l]
  | k+1,l => palette.flatMap fun c =>
      let next := l ++ [c]
      if good next then enumerate good k next else []

theorem enumerate_covers (good : List Colour → Bool) (l rest : List Colour)
    (h : ∀ k, k ≤ rest.length → good (l ++ rest.take k)) :
    l ++ rest ∈ enumerate good rest.length l := by
  induction rest generalizing l with
  | nil => simp [enumerate]
  | cons c rest ih =>
    have ok : good (l ++ [c]) := h 1 (by simp)
    have all (i : Colour) : i ∈ palette := by revert i; decide
    have hc := all c
    change l ++ c :: rest ∈ enumerate good (rest.length+1) l
    simp only [enumerate]
    apply List.mem_flatMap.mpr
    refine ⟨c,hc,?_⟩
    rw [if_pos ok]
    have step := ih (l ++ [c]) (fun k hk => by
      have a := h (k+1) (by simpa using hk)
      simpa [List.append_assoc] using a)
    simpa [List.append_assoc] using step

def ordinate (l : List Colour) (i : Nat) : Colour := l[i]?.getD 0
def inner (m : Nat) (l : List Colour) (i j : Nat) : Colour := ordinate l (index m i j)

def X (w : Six.Row) (i : Nat) (c : Colour) := w[6*i+c.val]!
def U (m : Nat) (w : Six.Row) (i j : Nat) := w[6*m+index m i j]!

def msum (m : Nat) (w : Six.Row) := total (vertices m) (fun i => total palette (X w i))
def usum (m : Nat) (w : Six.Row) := total (edges m) (fun e => U m w e.1 e.2)

def ordinaryGood (m : Nat) (w : Six.Row) (l : List Colour) :=
  decide (total (vertices m) (fun i => X w i (ordinate l i)) ≤
    total (edges m) (fun (i,j) => Wedge.diag (U m w i j) (ordinate l i) (ordinate l j)))

def internalGood (m : Nat) (w : Six.Row) (l : List Colour) :=
  decide (total (vertices m) (fun h => total (vertices m)
    (fun i => if i=h then 0 else X w i (inner m l i h))) ≤
    total (vertices m) (fun h => total (edges m) (fun (i,j) =>
      if i=h ∨ j=h then 0 else Wedge.diag (U m w i j) (inner m l i h) (inner m l j h))) +
    usum m w)

def check (m : Nat) (s : Labels) (w : Six.Row) :=
  decide (0 < usum m w ∧ usum m w ≤ msum m w) &&
  (edges m).all (fun (i,j) => decide (0 ≤ U m w i j)) &&
  (enumerate (partialOrdinary m s) m []).all (ordinaryGood m w) &&
  (enumerate (partialInternal m s) (edges m).length []).all (internalGood m w)

def rows := Six.parse (include_str "../certificates/k23_five_rows.txt")
def rowShape (m : Nat) (r : Six.Row) : Labels :=
  (r.extract 0 (edges m).length).toList.map Int.toNat
def rowWeights (m : Nat) (r : Six.Row) : Six.Row := r.extract (edges m).length r.size
def order (r : Six.Row) : Nat := if r.size = 36 then 4 else 5

theorem certificates : rows.all (fun r =>
    let m := order r
    check m (rowShape m r) (rowWeights m r)) = true := by native_decide

end K23.Five
