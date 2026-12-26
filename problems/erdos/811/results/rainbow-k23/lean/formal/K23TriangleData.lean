import K23Complement
import K23TriangleSum
import K23Twins
import K23Endpoints

namespace K23.Triangle
open Cut

abbrev Mask := Fin 64
def sides := (List.finRange 64).filter fun s => card (side s) == 3 && side s 0

def allCols : List Cols := Trace.palette.flatMap fun a =>
  Trace.palette.flatMap fun b => Trace.palette.map fun c => (a,b,c)

def allowed (p q r : Mask) := allCols.filter fun (a,b,c) =>
  side p a == side p b && side q a == side q c && side r b == side r c

def hits (s : Mask) (v : Cols) : Bool := decide (∀ i, covers v i = side s i)
def misses (s : Mask) (v : Cols) : Bool := decide (∀ i, covers v i = !(side s i))

def prune (ts : List Cols) : List Mask → List (List Cols)
  | [] => [ts]
  | s::ss =>
    if ts.any (hits s) && ts.any (misses s) then
      prune (ts.filter fun v => !hits s v) ss ++ prune (ts.filter fun v => !misses s v) ss
    else prune ts ss

abbrev Branch := List Cols × List Cols
def cases3 : List Branch :=
  sides.flatMap fun p => sides.flatMap fun q => sides.flatMap fun r =>
    let t := allowed p q r
    (prune t sides).map fun v => (v,t)

def X (w : Six.Row) (i : Colour) := w[1+i.val]!
def Y (w : Six.Row) (i : Colour) := w[7+i.val]!
def Z (w : Six.Row) (i : Colour) := w[13+i.val]!
def mass (w : Six.Row) := Trace.total Trace.palette (X w) +
    Trace.total Trace.palette (Y w) + Trace.total Trace.palette (Z w)

def lost (w : Six.Row) (a b c : Colour) :=
  X w a + X w b + Y w a + Y w c + Z w b + Z w c

def accepts (d : Branch) (w : Six.Row) : Bool :=
  let s := w[0]!
  let m := mass w
  w.size == 19 && decide (0 < s) && decide (2*s ≤ m) &&
    d.1.all (fun (a,b,c) => X w a + Y w b + Z w c ≤ s*agree a b c) &&
    d.2.all (fun (c,b,a) => lost w a b c + 5*s < 2*m + s*(3+agree a b c))

def pool := Six.parse (include_str "../certificates/k23_triangle_rows.txt")
def verify : List Branch → List Six.Row → Bool
  | [], [] => true
  | d :: ds, w :: ws => accepts d w && verify ds ws
  | _, _ => false

theorem certified : verify cases3 pool = true := by native_decide
end K23.Triangle
