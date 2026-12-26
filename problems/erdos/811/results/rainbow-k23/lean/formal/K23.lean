import Std

/-! Balanced colourings and the affine example. Lean 4.19.0, standard library only. -/
namespace K23

abbrev Colour := Fin 6
abbrev Point := Fin 25

def direction (p q : Point) : Colour :=
  let x := (q.val % 5 + 5 - p.val % 5) % 5
  let y := (q.val / 5 + 5 - p.val / 5) % 5
  if x = 0 then 5 else ⟨y * x^3 % 5, by omega⟩

def Balanced (n t : Nat) (f : Fin n → Fin n → Colour) : Prop :=
  (∀ p q, f p q = f q p) ∧
  ∀ p i, ((List.finRange n).filter fun q => q != p && f p q == i).length = t

def Rainbow {n : Nat} (f : Fin n → Fin n → Colour) : Prop :=
  ∃ x y a b c, [x,y,a,b,c].Nodup ∧
    ∀ i, i ∈ [f x a,f y a,f x b,f y b,f x c,f y c]

theorem order25 : ∃ f, Balanced 25 4 f ∧ ¬ Rainbow f := by
  refine ⟨direction, ⟨?_, ?_⟩, ?_⟩
  · native_decide
  · native_decide
  have line : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      (direction x y = direction x z ∨ direction x y = direction y z) →
      direction x z = direction y z := by native_decide
  rintro ⟨x,y,a,b,c,hd,all⟩
  simp at hd
  have diff : ∀ i j k l m n : Colour, (∀ s : Colour, s ∈ [i,j,k,l,m,n]) →
      i ≠ j ∧ k ≠ l ∧ m ≠ n := by native_decide
  obtain ⟨da,db,dc⟩ := diff _ _ _ _ _ _ all
  obtain ⟨⟨xy,xa,xb,xc⟩,⟨ya,yb,yc⟩,_⟩ := hd
  specialize all (direction x y)
  simp at all
  rcases all with h|h|h|h|h|h
  · exact da (line x y a xy xa ya (.inl h))
  · exact da (line x y a xy xa ya (.inr h))
  · exact db (line x y b xy xb yb (.inl h))
  · exact db (line x y b xy xb yb (.inr h))
  · exact dc (line x y c xy xc yc (.inl h))
  · exact dc (line x y c xy xc yc (.inr h))

-- At degree 6 the marked graph estimates in section 9 use ordered edges.
theorem marked (s m edges : Int) (hs : 0 ≤ s) (hn : s ≤ 37) (hm : m ≤ 4*s)
    (he : 2*edges ≤ (37-s)^2 + 32*s - 6*m) :
    8*edges + 29*m ≤ 4*37^2 := by
  have h := Int.mul_nonneg hs (show 0 ≤ 37-s by omega)
  rw [Int.mul_sub, Int.mul_comm s 37] at h
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm s 37] at he
  omega

-- All scores below are scaled by 3,600,000.
structure Block where
  x : Nat
  y : Nat
  z : Nat
  s : Nat

def blocks (q : Nat) : List Block :=
  (List.range (q+1)).flatMap fun x =>
    (List.range (q+1)).flatMap fun y =>
      let z := q-x-y
      if x ≤ y ∧ y ≤ z ∧ x+y+z = q then
        ((List.range (7-q+2*x)).filter fun s => (s+q)%2 == 0).map fun s => ⟨x,y,z,s⟩
      else []

def Block.q (b : Block) := b.x+b.y+b.z
def Block.arc (b : Block) (d : Nat) := (6-b.q+2*d+b.s)/2
def Block.cost (b : Block) :=
  100000*(3*(b.x^2+b.y^2+b.z^2)-b.q^2) + 150000*b.s^2

def weights (k j : Nat) (a b : Block) : Nat :=
  if j < k then 0 else
  let active := [a,b].filter fun u => u.s ≥ 6-k-j
  let alpha := if j = 1 then 657720 else 675000
  let cycle := match active with
    | [] => 2*alpha
    | [u] => min alpha (alpha * 2 * u.arc u.x / 9)
    | _ => 0
  let beta := if j = 1 then 170280 else 124128
  cycle + beta + (if k+max a.s b.s < 6-j then 29*beta/8 else 0)

def price (k : Nat) (a b : Block) : Nat :=
  if k = 1 then 7290000
  else if max (a.arc a.z) (b.arc b.z) ≤ 7-k then 7164000
  else if k = 2 then 4699980 else 4099968

def gain (k : Nat) := 2293000*(6-k)+75000*(6-k)^2
def score (k : Nat) (a b : Block) :=
  gain k - (price k a b + a.cost + b.cost + 25000*(k-2*a.q)^2 +
    200000*(k-max a.z b.z) + weights k 1 a b + weights k 2 a b)

def peak (k : Nat) : Nat :=
  if k ≥ 4 then gain k - (if k = 4 then 3299976 else 1620000)
  else ((List.range (k/2+1)).flatMap fun q =>
    (blocks q).flatMap fun a => (blocks (k-q)).map (score k a)).foldl max 0

def P := 1647923

theorem scores : (∀ i : Fin 5, peak (i.val+1) ≤ P) ∧ 2*peak 5 ≤ P := by
  native_decide

-- A low triangle cannot contain two edges of count at most four.
theorem noTwo (i j k : Nat) (hi : i ≤ 4) (hj : j ≤ 4) (hk : k ≤ 5)
    (triangle : 14 ≤ i+j+k) : False := by omega

-- H counts ordered pairs with k ≤ 4. L counts all low pairs.
-- D counts distinct ordered pairs joined by two H-edges.
theorem pathScore (p H L D : Int) (path : H-37 ≤ D)
    (disjoint : L+D ≤ 37*36)
    (pointwise : 2*p ≤ (P : Int)*(L+H)) :
    72*p ≤ 37*36*37*(P : Int) := by
  unfold P at *
  omega

-- All three sums range over 37*36 ordered pairs.
theorem aggregate (p cycles marks H L D : Int)
    (path : H-37 ≤ D) (disjoint : L+D ≤ 37*36)
    (pointwise : 2*p ≤ (P : Int)*(L+H))
    (arcs : 36*cycles ≤ 37*36*8*(657720+675000))
    (markedBound : 72*marks ≤ 37*36*37*(170280+124128))
    (trace : 37*36*4500000 ≤ p+cycles+marks+37*36*(3000000+202500)) :
    False := by
  have bound := pathScore p H L D path disjoint pointwise
  unfold P at bound
  omega
end K23
