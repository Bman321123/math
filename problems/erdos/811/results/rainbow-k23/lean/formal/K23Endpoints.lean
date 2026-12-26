import Std

/-! Independent finite verification for the degree-six endpoint estimates.
    Each test uses signed integers and reads the two original tables. -/
namespace Six

abbrev Triple := Nat × Nat × Nat
def colours := List.range 6
def triples : List Triple := colours.flatMap fun a =>
  colours.flatMap fun b => colours.map fun c => (a,b,c)

def bit (s i : Nat) := s &&& (1 <<< i) != 0
def masks (n : Nat) := (List.range 64).filter fun s =>
  (colours.filter (bit s)).length == n
def same (s i j : Nat) := bit s i == bit s j
def splits := (masks 3).filter fun s => bit s 0

-- All 91 containers for the third support.
def supports : List (Nat → Nat → Bool) :=
  (splits.map same) ++ ([0,1,2] : List Nat).flatMap fun size =>
    (masks size).flatMap fun b =>
      ((masks (2^size)).filter fun s => s &&& b == 0).map fun s =>
        fun i j => i == j || bit b i || bit b j || (!bit s i && !bit s j)

-- Off-diagonal supports use one bit per unordered pair, in lexicographic order.
def edges := colours.flatMap fun a =>
  (colours.filter (a < ·)).map fun b => (a,b)

def edgeMask (ok : Nat → Nat → Bool) : Nat :=
  edges.foldr (fun (a,b) m => 2*m + (if ok a b then 1 else 0)) 0

def matchings := (List.range 15).flatMap fun i =>
  (List.range i).flatMap fun j => (List.range j).filterMap fun k =>
    let vs := [i,j,k].flatMap fun l => [edges[l]!.1,edges[l]!.2]
    if vs.Nodup then some (2^i+2^j+2^k : Nat) else none

def covered : Bool :=
  let containers := supports.map edgeMask
  let ms := matchings
  (List.range 32768).all fun g =>
    (ms.any fun m => (m &&& g) == m) != (containers.any fun c => (g &&& c) == g)

theorem cover : edges.length = 15 ∧ matchings.length = 15 ∧ covered = true := by
  native_decide

def mask : Triple → Nat
  | (a,b,c) => (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)

abbrev Case := List Triple × List Triple
def branches : List Case := supports.flatMap fun ok =>
  let T := triples.filter fun (a,b,c) => same 7 a b && same 25 a c && ok b c
  let H := triples.filter fun (a,b,c) => same 7 b c && same 25 a c && ok a b
  let cuts := splits.filter fun s => T.any (fun x => mask x == s) &&
    T.any (fun x => mask x == 63-s)
  let choices := cuts.foldl (fun ts s => ts.flatMap fun t =>
    [t.filter (fun x => mask x != s), t.filter (fun x => mask x != 63-s)]) [T]
  choices.map fun t => (t,H)

def actions : List (Array Nat × Bool) :=
  [0,5].flatMap fun a => [1,2,3,4].flatMap fun b =>
    (if b ≤ 2 then [3,4] else [1,2]).map fun c =>
      let mate := fun i : Nat => if i ≤ 2 then 3-i else 7-i
      (#[a,b,mate b,c,mate c,5-a], (a == 5) != (b > 2))

def move (g : Array Nat × Bool) (C : Case) : Case :=
  let (p,s) := g
  (C.1.map (fun (a,b,c) => if s then (p[a]!,p[c]!,p[b]!) else (p[a]!,p[b]!,p[c]!)),
   C.2.map (fun (a,b,c) => if s then (p[b]!,p[a]!,p[c]!) else (p[a]!,p[b]!,p[c]!)))

abbrev Row := Array Int
def parse (data : String) : List Row :=
  (data.splitOn "\n").filterMap fun line =>
    let words := (line.trim.splitOn " ").filter (· != "")
    if words.isEmpty then none else (words.mapM String.toInt?).map List.toArray

def normal := parse (include_str "../certificates/k23_six_weights.txt")
def fixed := parse (include_str "../certificates/k23_six_fixed.txt")
def D : Int := 1000000
def sum (w : Row) (i j : Nat) := (w.extract i j).toList.sum

def base (w : Row) : Int :=
  let penalty := (w.extract 22 58).foldl (fun acc v =>
    acc + ([0,1,2,3,4,5,6] : List Int).foldl (fun m i => max m (i*v-i*i*D)) 0) 0
  6*sum w 0 18 + w[18]! - penalty

def arc (w : Row) (i a b : Nat) : Int :=
  if a == b then w[19+i]! else if w.size == 58 then 0
  else w[58+30*i+5*a+b-(if b>a then 1 else 0)]!

def rhs (w : Row) (a b c d i j : Nat) (inside : Bool) : Int :=
  let l := (if w.size == 58 then 24*D else 0)-w[21]!
  w[22+6*i+j]! + arc w 0 a b + arc w 1 c d + (if i == j then l else 0) +
    (if inside then l+w[19]!+w[20]!-w[18]! else 0)

def ordinary (w : Row) (t : Triple) : Bool :=
  let (a,b,c) := t
  w[a]! + w[6+b]! + w[12+c]! ≤ rhs w a b a c b c false

def internal (w : Row) (t : Triple) : Bool :=
  let (a,b,c) := t
  w[a]!+w[b]!+w[6+a]!+w[6+c]!+w[12+b]!+w[12+c]! ≤ rhs w b c a c a b true

def levels : List (Int × List (Int × Int)) :=
  [(2025000,[(1,6)]),(1990000,[(1,6),(2,5),(3,4)]),
   (1305550,[(2,6),(3,4)]),(1138880,[(3,6)]),(916660,[(4,6)]),(450000,[(5,6)])]

def exceptional (C : Case) : Bool :=
  let rows := (fixed.filter fun w => C.1.all (ordinary w)).map fun w =>
    (w, base w, sum w 58 88, sum w 88 118)
  !rows.isEmpty && levels.all fun (target,groups) =>
    groups.all fun (j,c) => groups.all fun (r,e) =>
      ([4,5,6,7,8,9] : List Int).all fun k =>
        (k < 6 && k+j+r < 14) ||
        let offset := if k < 6 then (6500000*k-109*D)+250000*k*(6-k)
                      else (24*k-214)*D+(k-6)*(9930000-k*D)
        let eligible := rows.filter fun (w,b,u,v) =>
          let bound := b+w[21]!*k-w[19]!*j-w[20]!*r-u*c-v*e
          let odd := 1-2*((D-bound)/(2*D))
          odd*D+offset ≥ 36*target
        C.2.all fun h => eligible.any fun row => internal row.1 h

def check (C : Case) : Bool :=
  let rows := normal.filter fun w => C.1.all (ordinary w)
  let ok := ([(3,2025000),(4,916660),(5,450000)] : List (Int × Int)).all fun (j,target) =>
    let eligible := rows.filter fun w =>
      (j < 5 || 2*w[21]! ≤ 35*D) &&
      base w + 6*w[21]! - j*(w[19]!+w[20]!) ≥ 214*D + 36*target
    C.2.all fun h => eligible.any fun w => internal w h
  ok || exceptional C

def validData : Bool :=
  normal.length == 46 && fixed.length == 15 &&
  normal.all (fun w => w.size == 58 && w[19]! ≥ 0 && w[20]! ≥ 0 && w[21]! ≥ 0) &&
  fixed.all (fun w => w.size == 118 && w[19]! ≥ 0 && w[20]! ≥ 0 &&
    (w.extract 58 118).all (· ≥ 0)) &&
  actions.all (fun (p,_) => p.size == 6 && colours.all (fun i => p.contains i))

theorem endpoints : validData = true ∧ supports.length = 91 ∧ branches.length = 528 ∧
    (branches.all fun C => actions.any fun g => check (move g C)) = true := by
  native_decide
end Six
