/-!
# Formal Disproof of Hart & Rowley (2025), arXiv:2502.00777, Conjecture 1.3 (`\label{conj2}`)

Standalone Lean 4 formalization — **zero Mathlib, zero `sorry`, zero `admit`,
zero custom `axiom`, zero `unsafe`, zero `partial`, zero `native_decide`**.
Every finite check is verified directly by the Lean 4 kernel via `decide`.

## Exact Definitions from Hart & Rowley (2025), `main.tex` lines 47–63

For a Coxeter system $(W, R)$:
1. $u$ is a **prefix** of $w$ iff $w = uv$ for some $v \in W$ with $\ell(w) = \ell(u) + \ell(v)$.
2. $\operatorname{ipref}(w) = \{u \in W : u \text{ is a prefix of } w \text{ and } o(u) = 2\}$.
   (Since $o(u) = 2 \iff u \neq 1 \land u^2 = 1$.)
3. $A(w) = \{u \in \operatorname{ipref}(w) : \ell(u) = \max_{v \in \operatorname{ipref}(w)} \ell(v)\}$.
4. $W$ has the **ancestor property** (Property 1.1 / Conjecture 1.2) iff $|A(w)| = 1$ for all $w \in W \setminus \{1\}$;
   the unique element of $A(w)$ is denoted $a(w)$.
5. **Ancestor decomposition** of $w \neq 1$: $w = a_1 \cdots a_k$ with $a_i = a(a_i \cdots a_k)$
   for $1 \le i < k$ and $a_k$ an involution. The **involution length** is $\operatorname{ilen}(w) = k$,
   with $\operatorname{ilen}(1) = 0$.
6. **Conjecture 1.3** (`\label{conj2}`): Suppose Conjecture 1.2 holds, and let $W$ be a finite Coxeter group.
   For each $w \in W$, $\operatorname{ilen}(w) \le \operatorname{rank}(W)$.

## What This File Proves (100% self-contained in the Lean 4 kernel)

1. Exact ring $\mathbb{Z}[\varphi]$ ($\varphi^2 = \varphi + 1$) and $3 \times 3$ matrices over $\mathbb{Z}[\varphi]$
   with the three simple reflections $s_1, s_2, s_3$ of $H_3$ ($m_{12} = 3, m_{23} = 5, m_{13} = 2$).
   Exact Coxeter orders are proved in $\mathrm{GL}_3(\mathbb{Z}[\varphi])$ (`h3_coxeter_relations`).
2. The abstract Coxeter group `H3Coxeter` presented by generators `s_0, s_1, s_2` and the exact Coxeter
   relations ($s_i^2 = 1$, $s_0 s_2 = s_2 s_0$, $s_0 s_1 s_0 = s_1 s_0 s_1$,
   $s_1 s_2 s_1 s_2 s_1 = s_2 s_1 s_2 s_1 s_2$), proved equivalent to the standard power presentation
   (`h3_power_relations`).
3. An explicit **group isomorphism** `H3Coxeter ≃ Fin 120` (`h3_presentation_equiv`) whose forward map
   agrees with matrix evaluation into $\mathrm{GL}_3(\mathbb{Z}[\varphi])$ (`mat_evalWord`), proved via
   a 396-step kernel-checked braid rewrite certificate for all $120 \times 3 = 360$ right multiplications.
   In particular, $|W(H_3)| = 120$ and $\operatorname{rank}(H_3) = 3$.
4. `len` is the **exact minimal Coxeter word length** in `H3Coxeter` (`h3_exact_length`).
5. $W(H_3)$ satisfies the **ancestor property** (`h3_has_ancestor_property`), and every non-identity
   element has a **unique ancestor decomposition** (`h3_ancestor_decomp_unique`).
6. **Disproof of Conjecture 1.3** (`h3_conj_1_3_counterexample`, `h3_conj_1_3_disproved`):
   For $w = s_2 s_1 s_3 s_2 s_3 s_2 s_1$ (0-indexed `[1, 0, 2, 1, 2, 1, 0]`, length 7),
   the unique ancestor decomposition is
   $$(s_2 s_1 s_3 s_2)(s_3)(s_2)(s_1),$$
   so $\operatorname{ilen}(w) = 4 > 3 = \operatorname{rank}(H_3)$.
7. Complete classification of all counterexamples in $H_3$ (`h3_conj_1_3_all_counterexamples`):
   exactly 3 elements (`55, 57, 68`) have $\operatorname{ilen}(w) > 3$, and all three have $\operatorname{ilen}(w) = 4$.
8. Disproof of Hart & Rowley's Section 3 suspicion (`h3_suffix_ilen_mismatch`):
   for $w = s_2 s_1 s_3 s_2 s_3 s_2 s_1$, $\operatorname{ilen}(w) = 4 \neq 3 = \operatorname{ilen}(w^{-1})$.

*Indexing note*: the paper labels the simple reflections $r_1, r_2, r_3$ (with $m_{12} = 3, m_{23} = 5, m_{13} = 2$).
In Lean we use 0-based indices `0, 1, 2 : Fin 3`, corresponding to $s_1, s_2, s_3$ respectively.
-/

namespace HartRowleyH3

/-! ## Section 1: Exact Arithmetic in `ℤ[φ]` (`φ² = φ + 1`) and `3×3` Matrices -/

/-- Exact element `a + b·φ` of `ℤ[φ]`, where `φ = (1 + √5)/2` satisfies `φ² = φ + 1`. -/
structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one  : ZPhi := ⟨1, 0⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
/-- `(a + bφ)(c + dφ) = (ac + bd) + (ad + bc + bd)φ` using `φ² = φ + 1`. -/
def mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

instance : Add ZPhi := ⟨add⟩
instance : Sub ZPhi := ⟨sub⟩
instance : Mul ZPhi := ⟨mul⟩
instance : Neg ZPhi := ⟨neg⟩

def blt (x y : ZPhi) : Bool :=
  if x.a == y.a then decide (x.b < y.b) else decide (x.a < y.a)

def beq (x y : ZPhi) : Bool := (x.a == y.a) && (x.b == y.b)

theorem beq_eq_true (x y : ZPhi) : beq x y = true ↔ x = y := by
  cases x; cases y; simp [beq]

theorem blt_irrefl (x : ZPhi) : blt x x = false := by
  simp [blt]

theorem blt_trans {x y z : ZPhi} (hxy : blt x y = true) (hyz : blt y z = true) :
    blt x z = true := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  cases z with | mk za zb =>
  simp only [blt] at hxy hyz ⊢
  split at hxy <;> split at hyz <;> split <;> simp_all <;> omega

end ZPhi

/-- Exact `3×3` matrix over `ℤ[φ]` stored in row-major order. -/
structure Mat3 where
  m00 : ZPhi
  m01 : ZPhi
  m02 : ZPhi
  m10 : ZPhi
  m11 : ZPhi
  m12 : ZPhi
  m20 : ZPhi
  m21 : ZPhi
  m22 : ZPhi
  deriving DecidableEq, Repr

namespace Mat3

def id : Mat3 :=
  ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩,
   ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩,
   ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩

def mul (A B : Mat3) : Mat3 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10 + A.m02 * B.m20,
   A.m00 * B.m01 + A.m01 * B.m11 + A.m02 * B.m21,
   A.m00 * B.m02 + A.m01 * B.m12 + A.m02 * B.m22,
   A.m10 * B.m00 + A.m11 * B.m10 + A.m12 * B.m20,
   A.m10 * B.m01 + A.m11 * B.m11 + A.m12 * B.m21,
   A.m10 * B.m02 + A.m11 * B.m12 + A.m12 * B.m22,
   A.m20 * B.m00 + A.m21 * B.m10 + A.m22 * B.m20,
   A.m20 * B.m01 + A.m21 * B.m11 + A.m22 * B.m21,
   A.m20 * B.m02 + A.m21 * B.m12 + A.m22 * B.m22⟩

instance : Mul Mat3 := ⟨mul⟩

def pow (A : Mat3) : Nat → Mat3
  | 0 => id
  | n + 1 => mul A (pow A n)

/-- Simple reflection `s_1` (index `0`). -/
def s1 : Mat3 :=
  ⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩,
   ⟨0, 0⟩,  ⟨1, 0⟩, ⟨0, 0⟩,
   ⟨0, 0⟩,  ⟨0, 0⟩, ⟨1, 0⟩⟩

/-- Simple reflection `s_2` (index `1`). -/
def s2 : Mat3 :=
  ⟨⟨1, 0⟩, ⟨0, 0⟩,  ⟨0, 0⟩,
   ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩,
   ⟨0, 0⟩, ⟨0, 0⟩,  ⟨1, 0⟩⟩

/-- Simple reflection `s_3` (index `2`). -/
def s3 : Mat3 :=
  ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩,
   ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩,
   ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩

def gen : Nat → Mat3
  | 0 => s1
  | 1 => s2
  | _ => s3

def toList (A : Mat3) : List ZPhi :=
  [A.m00, A.m01, A.m02, A.m10, A.m11, A.m12, A.m20, A.m21, A.m22]

def lexLT : List ZPhi → List ZPhi → Bool
  | x :: xs, y :: ys => if ZPhi.beq x y then lexLT xs ys else ZPhi.blt x y
  | _, _ => false

def blt (A B : Mat3) : Bool := lexLT (toList A) (toList B)

theorem lexLT_irrefl (xs : List ZPhi) : lexLT xs xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [lexLT, (ZPhi.beq_eq_true x x).mpr rfl, ih]

theorem lexLT_trans {xs ys zs : List ZPhi}
    (hxy : lexLT xs ys = true) (hyz : lexLT ys zs = true) :
    lexLT xs zs = true := by
  induction xs generalizing ys zs with
  | nil => simp [lexLT] at hxy
  | cons x xs ih =>
    cases ys with
    | nil => simp [lexLT] at hxy
    | cons y ys =>
      cases zs with
      | nil => simp [lexLT] at hyz
      | cons z zs =>
        simp only [lexLT] at hxy hyz ⊢
        cases h1 : ZPhi.beq x y <;> cases h2 : ZPhi.beq y z
        · simp [h1] at hxy; simp [h2] at hyz
          have hxz := ZPhi.blt_trans hxy hyz
          cases h3 : ZPhi.beq x z
          · simp [hxz]
          · have heq := (ZPhi.beq_eq_true x z).mp h3
            subst heq
            simp [ZPhi.blt_irrefl] at hxz
        · simp [h1] at hxy; simp [h2] at hyz
          have heq := (ZPhi.beq_eq_true y z).mp h2
          subst heq
          simp [h1, hxy]
        · simp [h1] at hxy; simp [h2] at hyz
          have heq := (ZPhi.beq_eq_true x y).mp h1
          subst heq
          simp [h2, hyz]
        · simp [h1] at hxy; simp [h2] at hyz
          have hxy' := (ZPhi.beq_eq_true x y).mp h1
          have hyz' := (ZPhi.beq_eq_true y z).mp h2
          subst hxy'; subst hyz'
          simp [(ZPhi.beq_eq_true x x).mpr rfl, ih hxy hyz]

theorem blt_irrefl (A : Mat3) : blt A A = false := lexLT_irrefl _
theorem blt_trans {A B C : Mat3} (h1 : blt A B = true) (h2 : blt B C = true) :
    blt A C = true := lexLT_trans h1 h2

end Mat3

/-- Exact Coxeter relations and exact pairwise orders for `s1, s2, s3` in `GL_3(ℤ[φ])`. -/
theorem h3_coxeter_relations :
    Mat3.s1 ≠ Mat3.id ∧ Mat3.s1 * Mat3.s1 = Mat3.id ∧
    Mat3.s2 ≠ Mat3.id ∧ Mat3.s2 * Mat3.s2 = Mat3.id ∧
    Mat3.s3 ≠ Mat3.id ∧ Mat3.s3 * Mat3.s3 = Mat3.id ∧
    Mat3.pow (Mat3.s1 * Mat3.s2) 1 ≠ Mat3.id ∧
    Mat3.pow (Mat3.s1 * Mat3.s2) 2 ≠ Mat3.id ∧
    Mat3.pow (Mat3.s1 * Mat3.s2) 3 = Mat3.id ∧
    Mat3.pow (Mat3.s2 * Mat3.s3) 1 ≠ Mat3.id ∧
    Mat3.pow (Mat3.s2 * Mat3.s3) 2 ≠ Mat3.id ∧
    Mat3.pow (Mat3.s2 * Mat3.s3) 3 ≠ Mat3.id ∧
    Mat3.pow (Mat3.s2 * Mat3.s3) 4 ≠ Mat3.id ∧
    Mat3.pow (Mat3.s2 * Mat3.s3) 5 = Mat3.id ∧
    Mat3.pow (Mat3.s1 * Mat3.s3) 1 ≠ Mat3.id ∧
    Mat3.pow (Mat3.s1 * Mat3.s3) 2 = Mat3.id := by
  decide

/-! ## Section 2: Utility Lemma for Linear Kernel Checks -/

private theorem checkRange {n : Nat} (f : Nat → Bool)
    (h : (List.range n).all f = true) : ∀ i, i < n → f i = true := by
  intro i hi
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

private theorem checkRange2 {n m : Nat} (f : Nat → Nat → Bool)
    (h : (List.range n).all (fun i => (List.range m).all (fun j => f i j)) = true) :
    ∀ i j, i < n → j < m → f i j = true := by
  intro i j hi hj
  exact checkRange (f i) (checkRange _ h i hi) j hj

/-! ## Section 3: The 120-Element `H_3` Table (Balanced Binary Dispatch) -/

/-- Exact `ℤ[φ]` matrix for element `i < 120`. -/
def matN (i : Nat) : Mat3 :=
  if i < 60 then
    if i < 30 then
      if i < 15 then
        if i < 7 then
          if i < 3 then
            (if i < 1 then ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ else (if i < 2 then ⟨⟨(-1), 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ else ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩))
          else
            (if i < 5 then (if i < 4 then ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨(-1), 0⟩⟩ else ⟨⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) else (if i < 6 then ⟨⟨(-1), 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨(-1), 0⟩⟩ else ⟨⟨(-1), 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩))
        else
          if i < 11 then
            (if i < 9 then (if i < 8 then ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨(-1), 0⟩⟩ else ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 1⟩⟩) else (if i < 10 then ⟨⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ else ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨(-1), 0⟩⟩))
          else
            (if i < 13 then (if i < 12 then ⟨⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 1⟩⟩ else ⟨⟨(-1), 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨(-1), 0⟩⟩) else (if i < 14 then ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 1⟩⟩ else ⟨⟨(-1), 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩))
      else
        if i < 22 then
          if i < 18 then
            (if i < 16 then ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, (-1)⟩⟩ else (if i < 17 then ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨(-1), 0⟩⟩ else ⟨⟨0, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 1⟩⟩))
          else
            (if i < 20 then (if i < 19 then ⟨⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩ else ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, (-1)⟩⟩) else (if i < 21 then ⟨⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 1⟩⟩ else ⟨⟨(-1), 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩))
        else
          if i < 26 then
            (if i < 24 then (if i < 23 then ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, (-1)⟩⟩ else ⟨⟨(-1), 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨0, (-1)⟩, ⟨1, 1⟩, ⟨0, (-1)⟩⟩) else (if i < 25 then ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨0, 0⟩⟩ else ⟨⟨0, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 1⟩⟩))
          else
            (if i < 28 then (if i < 27 then ⟨⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩ else ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, (-1)⟩⟩) else (if i < 29 then ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨0, (-1)⟩, ⟨1, 1⟩, ⟨0, (-1)⟩⟩ else ⟨⟨0, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨0, 0⟩⟩))
    else
      if i < 45 then
        if i < 37 then
          if i < 33 then
            (if i < 31 then ⟨⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩ else (if i < 32 then ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, (-1)⟩⟩ else ⟨⟨(-1), 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨1, 1⟩, ⟨0, (-1)⟩⟩))
          else
            (if i < 35 then (if i < 34 then ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨0, 0⟩⟩ else ⟨⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 1⟩⟩) else (if i < 36 then ⟨⟨(-1), 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩ else ⟨⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩))
        else
          if i < 41 then
            (if i < 39 then (if i < 38 then ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, (-1)⟩⟩ else ⟨⟨0, (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨(-1), (-1)⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨1, 1⟩, ⟨0, (-1)⟩⟩) else (if i < 40 then ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨0, 0⟩⟩ else ⟨⟨0, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 1⟩⟩))
          else
            (if i < 43 then (if i < 42 then ⟨⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩ else ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, (-1)⟩, ⟨0, 2⟩, ⟨(-1), (-1)⟩, ⟨0, (-1)⟩, ⟨1, 1⟩, ⟨0, (-1)⟩⟩) else (if i < 44 then ⟨⟨0, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨0, 0⟩⟩ else ⟨⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 1⟩⟩))
      else
        if i < 52 then
          if i < 48 then
            (if i < 46 then ⟨⟨(-1), 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩ else (if i < 47 then ⟨⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨1, 1⟩⟩ else ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩⟩))
          else
            (if i < 50 then (if i < 49 then ⟨⟨0, (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨0, 2⟩, ⟨(-1), (-1)⟩, ⟨0, (-1)⟩, ⟨1, 1⟩, ⟨0, (-1)⟩⟩ else ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 2⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨0, 0⟩⟩) else (if i < 51 then ⟨⟨0, 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 1⟩⟩ else ⟨⟨0, (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨(-1), (-1)⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩))
        else
          if i < 56 then
            (if i < 54 then (if i < 53 then ⟨⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨1, 1⟩⟩ else ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩⟩) else (if i < 55 then ⟨⟨0, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, (-2)⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 1⟩⟩ else ⟨⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-2)⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩))
          else
            (if i < 58 then (if i < 57 then ⟨⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 2⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨1, 1⟩⟩ else ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, (-2)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩⟩) else (if i < 59 then ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, (-1)⟩, ⟨0, 2⟩, ⟨(-1), (-1)⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨(-1), (-1)⟩⟩ else ⟨⟨0, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩⟩))
  else
    if i < 90 then
      if i < 75 then
        if i < 67 then
          if i < 63 then
            (if i < 61 then ⟨⟨0, 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, (-2)⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 1⟩⟩ else (if i < 62 then ⟨⟨0, (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨0, (-2)⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩ else ⟨⟨0, 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 2⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨1, 1⟩⟩))
          else
            (if i < 65 then (if i < 64 then ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, (-2)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩⟩ else ⟨⟨0, (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨0, 2⟩, ⟨(-1), (-1)⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨(-1), (-1)⟩⟩) else (if i < 66 then ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 2⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩⟩ else ⟨⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨0, (-1)⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨1, 1⟩⟩))
        else
          if i < 71 then
            (if i < 69 then (if i < 68 then ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩⟩ else ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, (-2)⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨(-1), (-1)⟩⟩) else (if i < 70 then ⟨⟨0, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩⟩ else ⟨⟨0, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, (-2)⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩⟩))
          else
            (if i < 73 then (if i < 72 then ⟨⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-2)⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩ else ⟨⟨0, 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, (-1)⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨1, 1⟩⟩) else (if i < 74 then ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩⟩ else ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, (-2)⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨(-1), (-1)⟩⟩))
      else
        if i < 82 then
          if i < 78 then
            (if i < 76 then ⟨⟨1, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩⟩ else (if i < 77 then ⟨⟨0, 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, (-2)⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩⟩ else ⟨⟨0, (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨0, (-2)⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩))
          else
            (if i < 80 then (if i < 79 then ⟨⟨0, (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨1, 1⟩, ⟨(-1), (-1)⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨(-1), (-1)⟩⟩ else ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩⟩) else (if i < 81 then ⟨⟨0, 1⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩⟩ else ⟨⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩))
        else
          if i < 86 then
            (if i < 84 then (if i < 83 then ⟨⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨0, (-1)⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨(-1), 0⟩, ⟨0, 1⟩⟩ else ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, (-1)⟩⟩) else (if i < 85 then ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨0, (-1)⟩, ⟨1, 1⟩, ⟨(-1), (-1)⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨(-1), (-1)⟩⟩ else ⟨⟨1, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨0, 0⟩⟩))
          else
            (if i < 88 then (if i < 87 then ⟨⟨1, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩⟩ else ⟨⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩) else (if i < 89 then ⟨⟨0, 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨0, (-1)⟩, ⟨1, 1⟩, ⟨0, (-1)⟩, ⟨(-1), 0⟩, ⟨0, 1⟩⟩ else ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, (-1)⟩⟩))
    else
      if i < 105 then
        if i < 97 then
          if i < 93 then
            (if i < 91 then ⟨⟨0, 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩⟩ else (if i < 92 then ⟨⟨0, (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩ else ⟨⟨0, (-1)⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨(-1), 0⟩, ⟨0, 1⟩⟩))
          else
            (if i < 95 then (if i < 94 then ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, (-1)⟩⟩ else ⟨⟨0, (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨1, 1⟩, ⟨(-1), (-1)⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, (-1)⟩⟩) else (if i < 96 then ⟨⟨1, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩⟩ else ⟨⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨(-1), (-1)⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩))
        else
          if i < 101 then
            (if i < 99 then (if i < 98 then ⟨⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨(-1), 0⟩, ⟨0, 1⟩⟩ else ⟨⟨1, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨(-1), 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, (-1)⟩⟩) else (if i < 100 then ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨0, (-1)⟩, ⟨1, 1⟩, ⟨(-1), (-1)⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, (-1)⟩⟩ else ⟨⟨0, 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨(-1), 0⟩, ⟨0, 1⟩⟩))
          else
            (if i < 103 then (if i < 102 then ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, (-1)⟩⟩ else ⟨⟨0, (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, (-1)⟩⟩) else (if i < 104 then ⟨⟨0, 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, (-1)⟩, ⟨1, 0⟩⟩ else ⟨⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, (-1)⟩, ⟨(-1), 0⟩, ⟨0, 1⟩⟩))
      else
        if i < 112 then
          if i < 108 then
            (if i < 106 then ⟨⟨1, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, (-1)⟩⟩ else (if i < 107 then ⟨⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, (-1)⟩⟩ else ⟨⟨1, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨(-1), (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, (-1)⟩, ⟨1, 0⟩⟩))
          else
            (if i < 110 then (if i < 109 then ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨(-1), 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, (-1)⟩⟩ else ⟨⟨0, 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, (-1)⟩, ⟨1, 0⟩⟩) else (if i < 111 then ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩⟩ else ⟨⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, (-1)⟩⟩))
        else
          if i < 116 then
            (if i < 114 then (if i < 113 then ⟨⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, (-1)⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, (-1)⟩, ⟨1, 0⟩⟩ else ⟨⟨1, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩⟩) else (if i < 115 then ⟨⟨1, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, (-1)⟩, ⟨1, 0⟩⟩ else ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨(-1), 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩⟩))
          else
            (if i < 118 then (if i < 117 then ⟨⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, (-1)⟩, ⟨1, 0⟩⟩ else ⟨⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨1, 0⟩, ⟨0, (-1)⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩⟩) else (if i < 119 then ⟨⟨1, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩⟩ else ⟨⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨(-1), 0⟩⟩))

/-- Right multiplication by simple reflections `(i·s1, i·s2, i·s3)`. -/
def rmulTriple (i : Nat) : Nat × Nat × Nat :=
  if i < 60 then
    if i < 30 then
      if i < 15 then
        if i < 7 then
          if i < 3 then
            (if i < 1 then (1, 2, 3) else (if i < 2 then (0, 4, 5) else (6, 0, 7)))
          else
            (if i < 5 then (if i < 4 then (5, 8, 0) else (9, 1, 10)) else (if i < 6 then (3, 11, 1) else (2, 9, 12)))
        else
          if i < 11 then
            (if i < 9 then (if i < 8 then (12, 13, 2) else (14, 3, 15)) else (if i < 10 then (4, 6, 16) else (16, 17, 4)))
          else
            (if i < 13 then (if i < 12 then (18, 5, 19) else (7, 20, 6)) else (if i < 14 then (21, 7, 22) else (8, 18, 23)))
      else
        if i < 22 then
          if i < 18 then
            (if i < 16 then (23, 24, 8) else (if i < 17 then (10, 25, 9) else (26, 10, 27)))
          else
            (if i < 20 then (if i < 19 then (11, 14, 28) else (28, 29, 11)) else (if i < 21 then (30, 12, 31) else (13, 30, 32)))
        else
          if i < 26 then
            (if i < 24 then (if i < 23 then (32, 33, 13) else (15, 34, 14)) else (if i < 25 then (35, 15, 33) else (36, 16, 37)))
          else
            (if i < 28 then (if i < 27 then (17, 36, 38) else (38, 39, 17)) else (if i < 29 then (19, 40, 18) else (41, 19, 39)))
    else
      if i < 45 then
        if i < 37 then
          if i < 33 then
            (if i < 31 then (20, 21, 42) else (if i < 32 then (42, 43, 20) else (22, 44, 21)))
          else
            (if i < 35 then (if i < 34 then (45, 22, 24) else (46, 23, 47)) else (if i < 36 then (24, 46, 45) else (25, 26, 48)))
        else
          if i < 41 then
            (if i < 39 then (if i < 38 then (48, 49, 25) else (27, 50, 26)) else (if i < 40 then (51, 27, 29) else (52, 28, 53)))
          else
            (if i < 43 then (if i < 42 then (29, 52, 51) else (31, 54, 30)) else (if i < 44 then (55, 31, 49) else (56, 32, 57)))
      else
        if i < 52 then
          if i < 48 then
            (if i < 46 then (33, 56, 35) else (if i < 47 then (34, 35, 58) else (58, 59, 34)))
          else
            (if i < 50 then (if i < 49 then (37, 60, 36) else (61, 37, 43)) else (if i < 51 then (62, 38, 63) else (39, 62, 41)))
        else
          if i < 56 then
            (if i < 54 then (if i < 53 then (40, 41, 64) else (64, 65, 40)) else (if i < 55 then (66, 42, 67) else (43, 66, 61)))
          else
            (if i < 58 then (if i < 57 then (44, 45, 68) else (68, 69, 44)) else (if i < 59 then (47, 70, 46) else (71, 47, 65)))
  else
    if i < 90 then
      if i < 75 then
        if i < 67 then
          if i < 63 then
            (if i < 61 then (72, 48, 73) else (if i < 62 then (49, 72, 55) else (50, 51, 74)))
          else
            (if i < 65 then (if i < 64 then (74, 75, 50) else (53, 76, 52)) else (if i < 66 then (77, 53, 59) else (54, 55, 78)))
        else
          if i < 71 then
            (if i < 69 then (if i < 68 then (78, 79, 54) else (57, 80, 56)) else (if i < 70 then (81, 57, 79) else (82, 58, 83)))
          else
            (if i < 73 then (if i < 72 then (59, 82, 77) else (60, 61, 84)) else (if i < 74 then (84, 85, 60) else (63, 86, 62)))
      else
        if i < 82 then
          if i < 78 then
            (if i < 76 then (87, 63, 85) else (if i < 77 then (88, 64, 89) else (65, 88, 71)))
          else
            (if i < 80 then (if i < 79 then (67, 90, 66) else (91, 67, 69)) else (if i < 81 then (92, 68, 93) else (69, 92, 91)))
        else
          if i < 86 then
            (if i < 84 then (if i < 83 then (70, 71, 94) else (94, 93, 70)) else (if i < 85 then (73, 95, 72) else (96, 73, 75)))
          else
            (if i < 88 then (if i < 87 then (97, 74, 98) else (75, 97, 96)) else (if i < 89 then (76, 77, 99) else (99, 98, 76)))
    else
      if i < 105 then
        if i < 97 then
          if i < 93 then
            (if i < 91 then (100, 78, 101) else (if i < 92 then (79, 100, 81) else (80, 81, 102)))
          else
            (if i < 95 then (if i < 94 then (102, 83, 80) else (83, 103, 82)) else (if i < 96 then (104, 84, 105) else (85, 104, 87)))
        else
          if i < 101 then
            (if i < 99 then (if i < 98 then (86, 87, 106) else (106, 89, 86)) else (if i < 100 then (89, 107, 88) else (90, 91, 108)))
          else
            (if i < 103 then (if i < 102 then (108, 105, 90) else (93, 109, 92)) else (if i < 104 then (109, 94, 110) else (95, 96, 111)))
      else
        if i < 112 then
          if i < 108 then
            (if i < 106 then (111, 101, 95) else (if i < 107 then (98, 112, 97) else (112, 99, 113)))
          else
            (if i < 110 then (if i < 109 then (101, 114, 100) else (103, 102, 115)) else (if i < 111 then (115, 113, 103) else (105, 116, 104)))
        else
          if i < 116 then
            (if i < 114 then (if i < 113 then (107, 106, 117) else (117, 110, 107)) else (if i < 115 then (116, 108, 118) else (110, 118, 109)))
          else
            (if i < 118 then (if i < 117 then (114, 111, 119) else (113, 119, 112)) else (if i < 119 then (119, 115, 114) else (118, 117, 116)))

def rmulN (i g : Nat) : Nat :=
  let t := rmulTriple i
  match g with
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

/-- Canonical reduced word (in `0, 1, 2`) for element `i < 120`. -/
def repN (i : Nat) : List Nat :=
  if i < 60 then
    if i < 30 then
      if i < 15 then
        if i < 7 then
          if i < 3 then
            (if i < 1 then [] else (if i < 2 then [0] else [1]))
          else
            (if i < 5 then (if i < 4 then [2] else [0, 1]) else (if i < 6 then [0, 2] else [1, 0]))
        else
          if i < 11 then
            (if i < 9 then (if i < 8 then [1, 2] else [2, 1]) else (if i < 10 then [0, 1, 0] else [0, 1, 2]))
          else
            (if i < 13 then (if i < 12 then [0, 2, 1] else [1, 0, 2]) else (if i < 14 then [1, 2, 1] else [2, 1, 0]))
      else
        if i < 22 then
          if i < 18 then
            (if i < 16 then [2, 1, 2] else (if i < 17 then [0, 1, 0, 2] else [0, 1, 2, 1]))
          else
            (if i < 20 then (if i < 19 then [0, 2, 1, 0] else [0, 2, 1, 2]) else (if i < 21 then [1, 0, 2, 1] else [1, 2, 1, 0]))
        else
          if i < 26 then
            (if i < 24 then (if i < 23 then [1, 2, 1, 2] else [2, 1, 0, 2]) else (if i < 25 then [2, 1, 2, 1] else [0, 1, 0, 2, 1]))
          else
            (if i < 28 then (if i < 27 then [0, 1, 2, 1, 0] else [0, 1, 2, 1, 2]) else (if i < 29 then [0, 2, 1, 0, 2] else [0, 2, 1, 2, 1]))
    else
      if i < 45 then
        if i < 37 then
          if i < 33 then
            (if i < 31 then [1, 0, 2, 1, 0] else (if i < 32 then [1, 0, 2, 1, 2] else [1, 2, 1, 0, 2]))
          else
            (if i < 35 then (if i < 34 then [1, 2, 1, 2, 1] else [2, 1, 0, 2, 1]) else (if i < 36 then [2, 1, 2, 1, 0] else [0, 1, 0, 2, 1, 0]))
        else
          if i < 41 then
            (if i < 39 then (if i < 38 then [0, 1, 0, 2, 1, 2] else [0, 1, 2, 1, 0, 2]) else (if i < 40 then [0, 1, 2, 1, 2, 1] else [0, 2, 1, 0, 2, 1]))
          else
            (if i < 43 then (if i < 42 then [0, 2, 1, 2, 1, 0] else [1, 0, 2, 1, 0, 2]) else (if i < 44 then [1, 0, 2, 1, 2, 1] else [1, 2, 1, 0, 2, 1]))
      else
        if i < 52 then
          if i < 48 then
            (if i < 46 then [1, 2, 1, 2, 1, 0] else (if i < 47 then [2, 1, 0, 2, 1, 0] else [2, 1, 0, 2, 1, 2]))
          else
            (if i < 50 then (if i < 49 then [0, 1, 0, 2, 1, 0, 2] else [0, 1, 0, 2, 1, 2, 1]) else (if i < 51 then [0, 1, 2, 1, 0, 2, 1] else [0, 1, 2, 1, 2, 1, 0]))
        else
          if i < 56 then
            (if i < 54 then (if i < 53 then [0, 2, 1, 0, 2, 1, 0] else [0, 2, 1, 0, 2, 1, 2]) else (if i < 55 then [1, 0, 2, 1, 0, 2, 1] else [1, 0, 2, 1, 2, 1, 0]))
          else
            (if i < 58 then (if i < 57 then [1, 2, 1, 0, 2, 1, 0] else [1, 2, 1, 0, 2, 1, 2]) else (if i < 59 then [2, 1, 0, 2, 1, 0, 2] else [2, 1, 0, 2, 1, 2, 1]))
  else
    if i < 90 then
      if i < 75 then
        if i < 67 then
          if i < 63 then
            (if i < 61 then [0, 1, 0, 2, 1, 0, 2, 1] else (if i < 62 then [0, 1, 0, 2, 1, 2, 1, 0] else [0, 1, 2, 1, 0, 2, 1, 0]))
          else
            (if i < 65 then (if i < 64 then [0, 1, 2, 1, 0, 2, 1, 2] else [0, 2, 1, 0, 2, 1, 0, 2]) else (if i < 66 then [0, 2, 1, 0, 2, 1, 2, 1] else [1, 0, 2, 1, 0, 2, 1, 0]))
        else
          if i < 71 then
            (if i < 69 then (if i < 68 then [1, 0, 2, 1, 0, 2, 1, 2] else [1, 2, 1, 0, 2, 1, 0, 2]) else (if i < 70 then [1, 2, 1, 0, 2, 1, 2, 1] else [2, 1, 0, 2, 1, 0, 2, 1]))
          else
            (if i < 73 then (if i < 72 then [2, 1, 0, 2, 1, 2, 1, 0] else [0, 1, 0, 2, 1, 0, 2, 1, 0]) else (if i < 74 then [0, 1, 0, 2, 1, 0, 2, 1, 2] else [0, 1, 2, 1, 0, 2, 1, 0, 2]))
      else
        if i < 82 then
          if i < 78 then
            (if i < 76 then [0, 1, 2, 1, 0, 2, 1, 2, 1] else (if i < 77 then [0, 2, 1, 0, 2, 1, 0, 2, 1] else [0, 2, 1, 0, 2, 1, 2, 1, 0]))
          else
            (if i < 80 then (if i < 79 then [1, 0, 2, 1, 0, 2, 1, 0, 2] else [1, 0, 2, 1, 0, 2, 1, 2, 1]) else (if i < 81 then [1, 2, 1, 0, 2, 1, 0, 2, 1] else [1, 2, 1, 0, 2, 1, 2, 1, 0]))
        else
          if i < 86 then
            (if i < 84 then (if i < 83 then [2, 1, 0, 2, 1, 0, 2, 1, 0] else [2, 1, 0, 2, 1, 0, 2, 1, 2]) else (if i < 85 then [0, 1, 0, 2, 1, 0, 2, 1, 0, 2] else [0, 1, 0, 2, 1, 0, 2, 1, 2, 1]))
          else
            (if i < 88 then (if i < 87 then [0, 1, 2, 1, 0, 2, 1, 0, 2, 1] else [0, 1, 2, 1, 0, 2, 1, 2, 1, 0]) else (if i < 89 then [0, 2, 1, 0, 2, 1, 0, 2, 1, 0] else [0, 2, 1, 0, 2, 1, 0, 2, 1, 2]))
    else
      if i < 105 then
        if i < 97 then
          if i < 93 then
            (if i < 91 then [1, 0, 2, 1, 0, 2, 1, 0, 2, 1] else (if i < 92 then [1, 0, 2, 1, 0, 2, 1, 2, 1, 0] else [1, 2, 1, 0, 2, 1, 0, 2, 1, 0]))
          else
            (if i < 95 then (if i < 94 then [1, 2, 1, 0, 2, 1, 0, 2, 1, 2] else [2, 1, 0, 2, 1, 0, 2, 1, 0, 2]) else (if i < 96 then [0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1] else [0, 1, 0, 2, 1, 0, 2, 1, 2, 1, 0]))
        else
          if i < 101 then
            (if i < 99 then (if i < 98 then [0, 1, 2, 1, 0, 2, 1, 0, 2, 1, 0] else [0, 1, 2, 1, 0, 2, 1, 0, 2, 1, 2]) else (if i < 100 then [0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2] else [1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0]))
          else
            (if i < 103 then (if i < 102 then [1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2] else [1, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2]) else (if i < 104 then [2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1] else [0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0]))
      else
        if i < 112 then
          if i < 108 then
            (if i < 106 then [0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2] else (if i < 107 then [0, 1, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2] else [0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1]))
          else
            (if i < 110 then (if i < 109 then [1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2] else [1, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1]) else (if i < 111 then [2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2] else [0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2]))
        else
          if i < 116 then
            (if i < 114 then (if i < 113 then [0, 1, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1] else [0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2]) else (if i < 115 then [1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1] else [1, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2]))
          else
            (if i < 118 then (if i < 117 then [0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1] else [0, 1, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2]) else (if i < 119 then [1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2] else [0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2]))

/-- Exact Coxeter length of element `i < 120`. -/
def lenN (i : Nat) : Nat :=
  if i < 60 then
    if i < 30 then
      if i < 15 then
        if i < 7 then
          if i < 3 then
            (if i < 1 then 0 else (if i < 2 then 1 else 1))
          else
            (if i < 5 then (if i < 4 then 1 else 2) else (if i < 6 then 2 else 2))
        else
          if i < 11 then
            (if i < 9 then (if i < 8 then 2 else 2) else (if i < 10 then 3 else 3))
          else
            (if i < 13 then (if i < 12 then 3 else 3) else (if i < 14 then 3 else 3))
      else
        if i < 22 then
          if i < 18 then
            (if i < 16 then 3 else (if i < 17 then 4 else 4))
          else
            (if i < 20 then (if i < 19 then 4 else 4) else (if i < 21 then 4 else 4))
        else
          if i < 26 then
            (if i < 24 then (if i < 23 then 4 else 4) else (if i < 25 then 4 else 5))
          else
            (if i < 28 then (if i < 27 then 5 else 5) else (if i < 29 then 5 else 5))
    else
      if i < 45 then
        if i < 37 then
          if i < 33 then
            (if i < 31 then 5 else (if i < 32 then 5 else 5))
          else
            (if i < 35 then (if i < 34 then 5 else 5) else (if i < 36 then 5 else 6))
        else
          if i < 41 then
            (if i < 39 then (if i < 38 then 6 else 6) else (if i < 40 then 6 else 6))
          else
            (if i < 43 then (if i < 42 then 6 else 6) else (if i < 44 then 6 else 6))
      else
        if i < 52 then
          if i < 48 then
            (if i < 46 then 6 else (if i < 47 then 6 else 6))
          else
            (if i < 50 then (if i < 49 then 7 else 7) else (if i < 51 then 7 else 7))
        else
          if i < 56 then
            (if i < 54 then (if i < 53 then 7 else 7) else (if i < 55 then 7 else 7))
          else
            (if i < 58 then (if i < 57 then 7 else 7) else (if i < 59 then 7 else 7))
  else
    if i < 90 then
      if i < 75 then
        if i < 67 then
          if i < 63 then
            (if i < 61 then 8 else (if i < 62 then 8 else 8))
          else
            (if i < 65 then (if i < 64 then 8 else 8) else (if i < 66 then 8 else 8))
        else
          if i < 71 then
            (if i < 69 then (if i < 68 then 8 else 8) else (if i < 70 then 8 else 8))
          else
            (if i < 73 then (if i < 72 then 8 else 9) else (if i < 74 then 9 else 9))
      else
        if i < 82 then
          if i < 78 then
            (if i < 76 then 9 else (if i < 77 then 9 else 9))
          else
            (if i < 80 then (if i < 79 then 9 else 9) else (if i < 81 then 9 else 9))
        else
          if i < 86 then
            (if i < 84 then (if i < 83 then 9 else 9) else (if i < 85 then 10 else 10))
          else
            (if i < 88 then (if i < 87 then 10 else 10) else (if i < 89 then 10 else 10))
    else
      if i < 105 then
        if i < 97 then
          if i < 93 then
            (if i < 91 then 10 else (if i < 92 then 10 else 10))
          else
            (if i < 95 then (if i < 94 then 10 else 10) else (if i < 96 then 11 else 11))
        else
          if i < 101 then
            (if i < 99 then (if i < 98 then 11 else 11) else (if i < 100 then 11 else 11))
          else
            (if i < 103 then (if i < 102 then 11 else 11) else (if i < 104 then 11 else 12))
      else
        if i < 112 then
          if i < 108 then
            (if i < 106 then 12 else (if i < 107 then 12 else 12))
          else
            (if i < 110 then (if i < 109 then 12 else 12) else (if i < 111 then 12 else 13))
        else
          if i < 116 then
            (if i < 114 then (if i < 113 then 13 else 13) else (if i < 115 then 13 else 13))
          else
            (if i < 118 then (if i < 117 then 14 else 14) else (if i < 119 then 14 else 15))

/-- Exact group inverse of element `i < 120`. -/
def invN (i : Nat) : Nat :=
  if i < 60 then
    if i < 30 then
      if i < 15 then
        if i < 7 then
          if i < 3 then
            (if i < 1 then 0 else (if i < 2 then 1 else 2))
          else
            (if i < 5 then (if i < 4 then 3 else 6) else (if i < 6 then 5 else 4))
        else
          if i < 11 then
            (if i < 9 then (if i < 8 then 8 else 7) else (if i < 10 then 9 else 14))
          else
            (if i < 13 then (if i < 12 then 12 else 11) else (if i < 14 then 13 else 10))
      else
        if i < 22 then
          if i < 18 then
            (if i < 16 then 15 else (if i < 17 then 18 else 21))
          else
            (if i < 20 then (if i < 19 then 16 else 23) else (if i < 21 then 20 else 17))
        else
          if i < 26 then
            (if i < 24 then (if i < 23 then 24 else 19) else (if i < 25 then 22 else 30))
          else
            (if i < 28 then (if i < 27 then 26 else 35) else (if i < 29 then 28 else 32))
    else
      if i < 45 then
        if i < 37 then
          if i < 33 then
            (if i < 31 then 25 else (if i < 32 then 34 else 29))
          else
            (if i < 35 then (if i < 34 then 33 else 31) else (if i < 36 then 27 else 36))
        else
          if i < 41 then
            (if i < 39 then (if i < 38 then 46 else 41) else (if i < 40 then 45 else 42))
          else
            (if i < 43 then (if i < 42 then 38 else 40) else (if i < 44 then 44 else 43))
      else
        if i < 52 then
          if i < 48 then
            (if i < 46 then 39 else (if i < 47 then 37 else 47))
          else
            (if i < 50 then (if i < 49 then 52 else 56) else (if i < 51 then 55 else 51))
        else
          if i < 56 then
            (if i < 54 then (if i < 53 then 48 else 58) else (if i < 55 then 54 else 50))
          else
            (if i < 58 then (if i < 57 then 49 else 59) else (if i < 59 then 53 else 57))
  else
    if i < 90 then
      if i < 75 then
        if i < 67 then
          if i < 63 then
            (if i < 61 then 66 else (if i < 62 then 62 else 61))
          else
            (if i < 65 then (if i < 64 then 71 else 64) else (if i < 66 then 68 else 60))
        else
          if i < 71 then
            (if i < 69 then (if i < 68 then 70 else 65) else (if i < 70 then 69 else 67))
          else
            (if i < 73 then (if i < 72 then 63 else 72) else (if i < 74 then 82 else 77))
      else
        if i < 82 then
          if i < 78 then
            (if i < 76 then 81 else (if i < 77 then 78 else 74))
          else
            (if i < 80 then (if i < 79 then 76 else 80) else (if i < 81 then 79 else 75))
        else
          if i < 86 then
            (if i < 84 then (if i < 83 then 73 else 83) else (if i < 85 then 88 else 92))
          else
            (if i < 88 then (if i < 87 then 91 else 87) else (if i < 89 then 84 else 94))
    else
      if i < 105 then
        if i < 97 then
          if i < 93 then
            (if i < 91 then 90 else (if i < 92 then 86 else 85))
          else
            (if i < 95 then (if i < 94 then 93 else 89) else (if i < 96 then 100 else 97))
        else
          if i < 101 then
            (if i < 99 then (if i < 98 then 96 else 102) else (if i < 100 then 99 else 95))
          else
            (if i < 103 then (if i < 102 then 103 else 98) else (if i < 104 then 101 else 104))
      else
        if i < 112 then
          if i < 108 then
            (if i < 106 then 109 else (if i < 107 then 106 else 108))
          else
            (if i < 110 then (if i < 109 then 107 else 105) else (if i < 111 then 110 else 112))
        else
          if i < 116 then
            (if i < 114 then (if i < 113 then 111 else 115) else (if i < 115 then 114 else 113))
          else
            (if i < 118 then (if i < 117 then 116 else 117) else (if i < 119 then 118 else 119))

/-- Unique ancestor `a(w)` of element `w` (`1 ≤ w < 120`; `0` for `w = 0`). -/
def ancN (i : Nat) : Nat :=
  if i < 60 then
    if i < 30 then
      if i < 15 then
        if i < 7 then
          if i < 3 then
            (if i < 1 then 0 else (if i < 2 then 1 else 2))
          else
            (if i < 5 then (if i < 4 then 3 else 1) else (if i < 6 then 5 else 2))
        else
          if i < 11 then
            (if i < 9 then (if i < 8 then 2 else 3) else (if i < 10 then 9 else 1))
          else
            (if i < 13 then (if i < 12 then 5 else 2) else (if i < 14 then 13 else 3))
      else
        if i < 22 then
          if i < 18 then
            (if i < 16 then 15 else (if i < 17 then 9 else 1))
          else
            (if i < 20 then (if i < 19 then 5 else 5) else (if i < 21 then 20 else 13))
        else
          if i < 26 then
            (if i < 24 then (if i < 23 then 13 else 15) else (if i < 25 then 15 else 9))
          else
            (if i < 28 then (if i < 27 then 26 else 1) else (if i < 29 then 28 else 5))
    else
      if i < 45 then
        if i < 37 then
          if i < 33 then
            (if i < 31 then 20 else (if i < 32 then 20 else 13))
          else
            (if i < 35 then (if i < 34 then 33 else 15) else (if i < 36 then 15 else 36))
        else
          if i < 41 then
            (if i < 39 then (if i < 38 then 9 else 26) else (if i < 40 then 5 else 28))
          else
            (if i < 43 then (if i < 42 then 5 else 20) else (if i < 44 then 20 else 13))
      else
        if i < 52 then
          if i < 48 then
            (if i < 46 then 33 else (if i < 47 then 15 else 47))
          else
            (if i < 50 then (if i < 49 then 36 else 20) else (if i < 51 then 26 else 51))
        else
          if i < 56 then
            (if i < 54 then (if i < 53 then 28 else 28) else (if i < 55 then 54 else 20))
          else
            (if i < 58 then (if i < 57 then 33 else 13) else (if i < 59 then 47 else 47))
  else
    if i < 90 then
      if i < 75 then
        if i < 67 then
          if i < 63 then
            (if i < 61 then 36 else (if i < 62 then 20 else 51))
          else
            (if i < 65 then (if i < 64 then 26 else 64) else (if i < 66 then 47 else 54))
        else
          if i < 71 then
            (if i < 69 then (if i < 68 then 54 else 33) else (if i < 70 then 69 else 47))
          else
            (if i < 73 then (if i < 72 then 47 else 72) else (if i < 74 then 36 else 51))
      else
        if i < 82 then
          if i < 78 then
            (if i < 76 then 26 else (if i < 77 then 64 else 47))
          else
            (if i < 80 then (if i < 79 then 54 else 69) else (if i < 81 then 33 else 69))
        else
          if i < 86 then
            (if i < 84 then (if i < 83 then 47 else 83) else (if i < 85 then 72 else 36))
          else
            (if i < 88 then (if i < 87 then 51 else 87) else (if i < 89 then 64 else 64))
    else
      if i < 105 then
        if i < 97 then
          if i < 93 then
            (if i < 91 then 90 else (if i < 92 then 69 else 69))
          else
            (if i < 95 then (if i < 94 then 93 else 83) else (if i < 96 then 72 else 87))
        else
          if i < 101 then
            (if i < 99 then (if i < 98 then 87 else 64) else (if i < 100 then 99 else 90))
          else
            (if i < 103 then (if i < 102 then 90 else 93) else (if i < 104 then 83 else 104))
      else
        if i < 112 then
          if i < 108 then
            (if i < 106 then 90 else (if i < 107 then 106 else 99))
          else
            (if i < 110 then (if i < 109 then 90 else 93) else (if i < 111 then 110 else 104))
        else
          if i < 116 then
            (if i < 114 then (if i < 113 then 106 else 110) else (if i < 115 then 114 else 110))
          else
            (if i < 118 then (if i < 117 then 116 else 117) else (if i < 119 then 118 else 119))

/-- Complete list of the 31 involutions in `H_3`. -/
def invList : List Nat := [1, 2, 3, 5, 9, 13, 15, 20, 26, 28, 33, 36, 47, 51, 54, 64, 69, 72, 83, 87, 90, 93, 99, 104, 106, 110, 114, 116, 117, 118, 119]

/-- Sorted indices of the 120 matrices in strictly increasing `Mat3.blt` order. -/
def sortedIdx : List Nat := [87, 97, 96, 106, 104, 112, 111, 117, 116, 119, 35, 21, 45, 32, 14, 6, 23, 12, 1, 5, 81, 92, 41, 26, 55, 71, 52, 36, 66, 82, 91, 102, 51, 38, 61, 77, 64, 48, 78, 94, 18, 9, 46, 30, 56, 44, 20, 34, 4, 11, 100, 109, 72, 88, 62, 50, 76, 60, 103, 90, 28, 16, 58, 42, 68, 57, 31, 47, 10, 19, 108, 115, 84, 99, 74, 63, 89, 73, 110, 101, 25, 40, 70, 54, 43, 59, 80, 69, 17, 29, 37, 53, 83, 67, 49, 65, 93, 79, 27, 39, 114, 118, 107, 95, 113, 105, 86, 75, 98, 85, 0, 3, 2, 8, 7, 15, 13, 24, 22, 33]

/-- Inverse permutation mapping `i < 120` to its position in `sortedIdx`. -/
def posInSorted (i : Nat) : Nat :=
  if i < 60 then
    if i < 30 then
      if i < 15 then
        if i < 7 then
          if i < 3 then
            (if i < 1 then 110 else (if i < 2 then 18 else 112))
          else
            (if i < 5 then (if i < 4 then 111 else 48) else (if i < 6 then 19 else 15))
        else
          if i < 11 then
            (if i < 9 then (if i < 8 then 114 else 113) else (if i < 10 then 41 else 68))
          else
            (if i < 13 then (if i < 12 then 49 else 17) else (if i < 14 then 116 else 14))
      else
        if i < 22 then
          if i < 18 then
            (if i < 16 then 115 else (if i < 17 then 61 else 88))
          else
            (if i < 20 then (if i < 19 then 40 else 69) else (if i < 21 then 46 else 11))
        else
          if i < 26 then
            (if i < 24 then (if i < 23 then 118 else 16) else (if i < 25 then 117 else 80))
          else
            (if i < 28 then (if i < 27 then 23 else 98) else (if i < 29 then 60 else 89))
    else
      if i < 45 then
        if i < 37 then
          if i < 33 then
            (if i < 31 then 43 else (if i < 32 then 66 else 13))
          else
            (if i < 35 then (if i < 34 then 119 else 47) else (if i < 36 then 10 else 27))
        else
          if i < 41 then
            (if i < 39 then (if i < 38 then 90 else 33) else (if i < 40 then 99 else 81))
          else
            (if i < 43 then (if i < 42 then 22 else 63) else (if i < 44 then 84 else 45))
      else
        if i < 52 then
          if i < 48 then
            (if i < 46 then 12 else (if i < 47 then 42 else 67))
          else
            (if i < 50 then (if i < 49 then 37 else 94) else (if i < 51 then 55 else 32))
        else
          if i < 56 then
            (if i < 54 then (if i < 53 then 26 else 91) else (if i < 55 then 83 else 24))
          else
            (if i < 58 then (if i < 57 then 44 else 65) else (if i < 59 then 62 else 85))
  else
    if i < 90 then
      if i < 75 then
        if i < 67 then
          if i < 63 then
            (if i < 61 then 57 else (if i < 62 then 34 else 54))
          else
            (if i < 65 then (if i < 64 then 75 else 36) else (if i < 66 then 95 else 28))
        else
          if i < 71 then
            (if i < 69 then (if i < 68 then 93 else 64) else (if i < 70 then 87 else 82))
          else
            (if i < 73 then (if i < 72 then 25 else 52) else (if i < 74 then 77 else 74))
      else
        if i < 82 then
          if i < 78 then
            (if i < 76 then 107 else (if i < 77 then 56 else 35))
          else
            (if i < 80 then (if i < 79 then 38 else 97) else (if i < 81 then 86 else 20))
        else
          if i < 86 then
            (if i < 84 then (if i < 83 then 29 else 92) else (if i < 85 then 72 else 109))
          else
            (if i < 88 then (if i < 87 then 106 else 0) else (if i < 89 then 53 else 76))
    else
      if i < 105 then
        if i < 97 then
          if i < 93 then
            (if i < 91 then 59 else (if i < 92 then 30 else 21))
          else
            (if i < 95 then (if i < 94 then 96 else 39) else (if i < 96 then 103 else 2))
        else
          if i < 101 then
            (if i < 99 then (if i < 98 then 1 else 108) else (if i < 100 then 73 else 50))
          else
            (if i < 103 then (if i < 102 then 79 else 31) else (if i < 104 then 58 else 4))
      else
        if i < 112 then
          if i < 108 then
            (if i < 106 then 105 else (if i < 107 then 3 else 102))
          else
            (if i < 110 then (if i < 109 then 70 else 51) else (if i < 111 then 78 else 6))
        else
          if i < 116 then
            (if i < 114 then (if i < 113 then 5 else 104) else (if i < 115 then 100 else 71))
          else
            (if i < 118 then (if i < 117 then 8 else 7) else (if i < 119 then 101 else 9))

/-- Evaluate a generator word starting from element `u`. -/
def evalFromN : Nat → List Nat → Nat
  | u, [] => u
  | u, g :: gs => evalFromN (rmulN u g) gs

def evalWordN (ws : List Nat) : Nat := evalFromN 0 ws

def mulN (u v : Nat) : Nat := evalFromN u (repN v)

def evalMatFrom (A : Mat3) : List Nat → Mat3
  | [] => A
  | g :: gs => evalMatFrom (A * Mat3.gen g) gs

def evalMat (ws : List Nat) : Mat3 := evalMatFrom Mat3.id ws

/-! ### Kernel Verification of Matrix Representation Integrity -/

private theorem rmul_lt_120_chk :
    (List.range 120).all (fun i =>
      (List.range 3).all (fun g => decide (rmulN i g < 120))) = true := by
  decide

theorem rmulN_lt (i g : Nat) (hi : i < 120) (hg : g < 3) : rmulN i g < 120 :=
  of_decide_eq_true (checkRange2 _ rmul_lt_120_chk i g hi hg)

private theorem inv_lt_120_chk :
    (List.range 120).all (fun i => decide (invN i < 120)) = true := by
  decide

theorem invN_lt (i : Nat) (hi : i < 120) : invN i < 120 :=
  of_decide_eq_true (checkRange _ inv_lt_120_chk i hi)

theorem evalFromN_lt (u : Nat) (ws : List Nat) (hu : u < 120)
    (hws : ∀ g ∈ ws, g < 3) : evalFromN u ws < 120 := by
  induction ws generalizing u with
  | nil => exact hu
  | cons g gs ih =>
    exact ih (rmulN u g) (rmulN_lt u g hu (hws g (List.mem_cons_self ..)))
      (fun x hx => hws x (List.mem_cons_of_mem _ hx))

theorem evalFromN_append (u : Nat) (xs ys : List Nat) :
    evalFromN u (xs ++ ys) = evalFromN (evalFromN u xs) ys := by
  induction xs generalizing u with
  | nil => rfl
  | cons g gs ih => exact ih (rmulN u g)

private theorem matN_rmul_chk :
    (List.range 120).all (fun i =>
      (List.range 3).all (fun g => decide (matN (rmulN i g) = matN i * Mat3.gen g))) = true := by
  decide

theorem matN_rmul (i g : Nat) (hi : i < 120) (hg : g < 3) :
    matN (rmulN i g) = matN i * Mat3.gen g :=
  of_decide_eq_true (checkRange2 _ matN_rmul_chk i g hi hg)

private theorem rep_valid_chk :
    (List.range 120).all (fun i =>
      (repN i).all (fun g => decide (g < 3)) &&
      decide (evalWordN (repN i) = i) &&
      decide ((repN i).length = lenN i)) = true := by
  decide

theorem repN_lt (i : Nat) (hi : i < 120) : ∀ g ∈ repN i, g < 3 := by
  have h := checkRange _ rep_valid_chk i hi
  simp only [Bool.and_eq_true] at h
  intro g hg
  exact of_decide_eq_true (List.all_eq_true.mp h.1.1 g hg)

theorem evalWordN_repN (i : Nat) (hi : i < 120) : evalWordN (repN i) = i := by
  have h := checkRange _ rep_valid_chk i hi
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.2

theorem repN_length (i : Nat) (hi : i < 120) : (repN i).length = lenN i := by
  have h := checkRange _ rep_valid_chk i hi
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.2

theorem mulN_lt (u v : Nat) (hu : u < 120) (hv : v < 120) : mulN u v < 120 :=
  evalFromN_lt u (repN v) hu (repN_lt v hv)

theorem matN_evalFromN (u : Nat) (ws : List Nat) (hu : u < 120)
    (hws : ∀ g ∈ ws, g < 3) :
    matN (evalFromN u ws) = evalMatFrom (matN u) ws := by
  induction ws generalizing u with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalFromN, evalMatFrom]
    have hg := hws g (List.mem_cons_self ..)
    rw [ih (rmulN u g) (rmulN_lt u g hu hg) (fun x hx => hws x (List.mem_cons_of_mem _ hx))]
    rw [matN_rmul u g hu hg]

theorem matN_evalWord (ws : List Nat) (hws : ∀ g ∈ ws, g < 3) :
    matN (evalWordN ws) = evalMat ws :=
  matN_evalFromN 0 ws (by decide) hws

/-- Strict sortedness check (only 119 comparisons) proving the 120 matrices are pairwise distinct. -/
private def isMatSorted : List Nat → Bool
  | a :: b :: rest => Mat3.blt (matN a) (matN b) && isMatSorted (b :: rest)
  | _ => true

private theorem sortedIdx_ok :
    isMatSorted sortedIdx = true ∧
    (List.range 120).all (fun i =>
      decide (posInSorted i < sortedIdx.length) &&
      decide (sortedIdx.getD (posInSorted i) 0 = i)) = true := by
  decide

private theorem isMatSorted_blt {xs : List Nat} (hs : isMatSorted xs = true)
    {p q : Nat} (hpq : p < q) (hq : q < xs.length) :
    Mat3.blt (matN (xs.getD p 0)) (matN (xs.getD q 0)) = true := by
  induction xs generalizing p q with
  | nil => simp at hq
  | cons a rest ih =>
    cases rest with
    | nil => simp at hq; omega
    | cons b tail =>
      simp only [isMatSorted, Bool.and_eq_true] at hs
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          cases q' with
          | zero => exact hs.1
          | succ q'' =>
            have hbq := ih hs.2 (p := 0) (q := q'' + 1) (by omega) (by simp at hq ⊢; omega)
            exact Mat3.blt_trans hs.1 hbq
      | succ p' =>
        cases q with
        | zero => omega
        | succ q' =>
          exact ih hs.2 (p := p') (q := q') (by omega) (by simp at hq ⊢; omega)

/-- The 120 matrices `matN i` (`i < 120`) are pairwise distinct. -/
theorem matN_injective {i j : Nat} (hi : i < 120) (hj : j < 120)
    (heq : matN i = matN j) : i = j := by
  have hpi := checkRange _ sortedIdx_ok.2 i hi
  have hpj := checkRange _ sortedIdx_ok.2 j hj
  simp only [Bool.and_eq_true] at hpi hpj
  have hpi_lt := of_decide_eq_true hpi.1
  have hpj_lt := of_decide_eq_true hpj.1
  have hgi := of_decide_eq_true hpi.2
  have hgj := of_decide_eq_true hpj.2
  by_cases hlt : posInSorted i < posInSorted j
  · have hb := isMatSorted_blt sortedIdx_ok.1 hlt hpj_lt
    rw [hgi, hgj, heq, Mat3.blt_irrefl] at hb
    exact Bool.noConfusion hb
  · by_cases hgt : posInSorted j < posInSorted i
    · have hb := isMatSorted_blt sortedIdx_ok.1 hgt hpi_lt
      rw [hgi, hgj, heq, Mat3.blt_irrefl] at hb
      exact Bool.noConfusion hb
    · have hpeq : posInSorted i = posInSorted j := by omega
      rw [← hgi, ← hgj, hpeq]

private theorem zphi_mk_eq {a1 b1 a2 b2 : Int} (h1 : a1 = a2) (h2 : b1 = b2) :
    ZPhi.mk a1 b1 = ZPhi.mk a2 b2 := by rw [h1, h2]

private theorem zphi_add_mk (x y : ZPhi) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
private theorem zphi_mul_mk (x y : ZPhi) :
    x * y = ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩ := rfl

private theorem zphi_add_assoc (x y z : ZPhi) : (x + y) + z = x + (y + z) := by
  cases x; cases y; cases z
  simp only [zphi_add_mk, Int.add_assoc]

private theorem zphi_add_comm (x y : ZPhi) : x + y = y + x := by
  cases x; cases y
  simp only [zphi_add_mk, Int.add_comm]

private theorem zphi_add_zero (x : ZPhi) : x + ZPhi.zero = x := by
  cases x
  simp only [zphi_add_mk, ZPhi.zero, Int.add_zero]

private theorem zphi_zero_add (x : ZPhi) : ZPhi.zero + x = x := by
  cases x
  simp only [zphi_add_mk, ZPhi.zero, Int.zero_add]

private theorem zphi_mul_zero (x : ZPhi) : x * ZPhi.zero = ZPhi.zero := by
  cases x
  simp only [zphi_mul_mk, ZPhi.zero, Int.mul_zero, Int.add_zero]

private theorem zphi_zero_mul (x : ZPhi) : ZPhi.zero * x = ZPhi.zero := by
  cases x
  simp only [zphi_mul_mk, ZPhi.zero, Int.zero_mul, Int.add_zero]

private theorem zphi_mul_one (x : ZPhi) : x * ZPhi.one = x := by
  cases x
  simp only [zphi_mul_mk, ZPhi.one, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]

private theorem zphi_one_mul (x : ZPhi) : ZPhi.one * x = x := by
  cases x
  simp only [zphi_mul_mk, ZPhi.one, Int.one_mul, Int.zero_mul, Int.add_zero]

private theorem int_add_rearr_mul (a b c d e f : Int) :
    ((a * c + b * d) * e + (a * d + b * c + b * d) * f) =
    a * (c * e + d * f) + b * (c * f + d * e + d * f) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  omega

private theorem zphi_mul_assoc (x y z : ZPhi) : (x * y) * z = x * (y * z) := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  cases z with | mk za zb =>
  simp only [zphi_mul_mk]
  apply zphi_mk_eq
  · exact int_add_rearr_mul xa xb ya yb za zb
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    omega

private theorem zphi_left_distrib (x y z : ZPhi) : x * (y + z) = x * y + x * z := by
  cases x; cases y; cases z
  simp only [zphi_mul_mk, zphi_add_mk, Int.mul_add]
  apply zphi_mk_eq <;> omega

private theorem zphi_right_distrib (x y z : ZPhi) : (x + y) * z = x * z + y * z := by
  cases x; cases y; cases z
  simp only [zphi_mul_mk, zphi_add_mk, Int.add_mul]
  apply zphi_mk_eq <;> omega

private theorem zphi_dot3_assoc (a0 a1 a2 : ZPhi)
    (b00 b01 b02 b10 b11 b12 b20 b21 b22 c0 c1 c2 : ZPhi) :
    (a0 * b00 + a1 * b10 + a2 * b20) * c0 +
    (a0 * b01 + a1 * b11 + a2 * b21) * c1 +
    (a0 * b02 + a1 * b12 + a2 * b22) * c2 =
    a0 * (b00 * c0 + b01 * c1 + b02 * c2) +
    a1 * (b10 * c0 + b11 * c1 + b12 * c2) +
    a2 * (b20 * c0 + b21 * c1 + b22 * c2) := by
  simp only [zphi_left_distrib, zphi_right_distrib, zphi_mul_assoc, zphi_add_assoc]
  have swap1 : ∀ p q r s t u v w x : ZPhi,
      p + (q + (r + (s + (t + (u + (v + (w + x))))))) =
      p + (s + (v + (q + (t + (w + (r + (u + x))))))) := by
    intro p q r s t u v w x
    cases p; cases q; cases r; cases s; cases t; cases u; cases v; cases w; cases x
    simp only [zphi_add_mk]
    apply zphi_mk_eq <;> omega
  exact swap1 _ _ _ _ _ _ _ _ _

theorem mat_mul_assoc (A B C : Mat3) : (A * B) * C = A * (B * C) := by
  cases A; cases B; cases C
  simp only [HMul.hMul, Mul.mul, Mat3.mul]
  congr 1 <;> exact zphi_dot3_assoc ..

theorem mat_id_mul (A : Mat3) : Mat3.id * A = A := by
  cases A
  change Mat3.mk _ _ _ _ _ _ _ _ _ = Mat3.mk _ _ _ _ _ _ _ _ _
  congr 1 <;> (simp only [Mat3.id]; change _ = _; simp only [show (⟨1, 0⟩ : ZPhi) = ZPhi.one from rfl,
    show (⟨0, 0⟩ : ZPhi) = ZPhi.zero from rfl, zphi_one_mul, zphi_zero_mul, zphi_zero_add, zphi_add_zero])

theorem mat_mul_id (A : Mat3) : A * Mat3.id = A := by
  cases A
  change Mat3.mk _ _ _ _ _ _ _ _ _ = Mat3.mk _ _ _ _ _ _ _ _ _
  congr 1 <;> (simp only [Mat3.id]; change _ = _; simp only [show (⟨1, 0⟩ : ZPhi) = ZPhi.one from rfl,
    show (⟨0, 0⟩ : ZPhi) = ZPhi.zero from rfl, zphi_mul_one, zphi_mul_zero, zphi_zero_add, zphi_add_zero])

theorem evalMatFrom_mul (A B : Mat3) (ws : List Nat) :
    evalMatFrom (A * B) ws = A * evalMatFrom B ws := by
  induction ws generalizing B with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalMatFrom, mat_mul_assoc]
    exact ih (B * Mat3.gen g)

theorem matN_mulN (u v : Nat) (hu : u < 120) (hv : v < 120) :
    matN (mulN u v) = matN u * matN v := by
  unfold mulN
  rw [matN_evalFromN u (repN v) hu (repN_lt v hv)]
  have heq : evalMatFrom (matN u) (repN v) = matN u * evalMat (repN v) := by
    unfold evalMat
    rw [← evalMatFrom_mul, mat_mul_id]
  rw [heq, ← matN_evalWord (repN v) (repN_lt v hv), evalWordN_repN v hv]

theorem matN_evalWord_rmul (u : Nat) (ws : List Nat) (hu : u < 120)
    (hws : ∀ g ∈ ws, g < 3) :
    matN (evalFromN u ws) = matN u * evalMat ws := by
  rw [matN_evalFromN u ws hu hws]
  unfold evalMat
  rw [← evalMatFrom_mul, mat_mul_id]

private theorem inv_chk :
    (List.range 120).all (fun i =>
      decide (mulN i (invN i) = 0) && decide (mulN (invN i) i = 0)) = true := by
  decide

theorem mulN_inv_right (i : Nat) (hi : i < 120) : mulN i (invN i) = 0 := by
  have h := checkRange _ inv_chk i hi
  exact of_decide_eq_true (Bool.and_eq_true .. |>.mp h).1

theorem mulN_inv_left (i : Nat) (hi : i < 120) : mulN (invN i) i = 0 := by
  have h := checkRange _ inv_chk i hi
  exact of_decide_eq_true (Bool.and_eq_true .. |>.mp h).2

/-! ## Section 4: Abstract Coxeter Presentation `H3Coxeter ≃ Fin 120` -/

/-- Exact generator type for `H_3` (`0 = s_1`, `1 = s_2`, `2 = s_3`). -/
abbrev Gen := Fin 3

/-- Elementary Coxeter defining relations of `H_3` (`m_{12} = 3, m_{23} = 5, m_{13} = 2`). -/
inductive H3Rel : List Gen → List Gen → Prop
  | inv (u v : List Gen) (g : Gen) : H3Rel (u ++ [g, g] ++ v) (u ++ v)
  | braid13 (u v : List Gen) : H3Rel (u ++ [0, 2] ++ v) (u ++ [2, 0] ++ v)
  | braid12 (u v : List Gen) : H3Rel (u ++ [0, 1, 0] ++ v) (u ++ [1, 0, 1] ++ v)
  | braid23 (u v : List Gen) :
      H3Rel (u ++ [1, 2, 1, 2, 1] ++ v) (u ++ [2, 1, 2, 1, 2] ++ v)

/-- The abstract Coxeter group `W(H_3)` defined by its Coxeter presentation. -/
def H3Coxeter : Type := Quot H3Rel

namespace H3Coxeter

def mk (ws : List Gen) : H3Coxeter := Quot.mk H3Rel ws
def one : H3Coxeter := mk []
def gen (g : Gen) : H3Coxeter := mk [g]

theorem eq_append_left (u : List Gen) {xs ys : List Gen} (h : mk xs = mk ys) :
    mk (u ++ xs) = mk (u ++ ys) := by
  have liftPre : ∀ {p q : List Gen}, H3Rel p q → mk (u ++ p) = mk (u ++ q) := by
    intro p q hr
    cases hr with
    | inv x y g =>
      have h' : mk (u ++ x ++ [g, g] ++ y) = mk (u ++ x ++ y) :=
        Quot.sound (H3Rel.inv (u ++ x) y g)
      simpa only [List.append_assoc] using h'
    | braid13 x y =>
      have h' : mk (u ++ x ++ [0, 2] ++ y) = mk (u ++ x ++ [2, 0] ++ y) :=
        Quot.sound (H3Rel.braid13 (u ++ x) y)
      simpa only [List.append_assoc] using h'
    | braid12 x y =>
      have h' : mk (u ++ x ++ [0, 1, 0] ++ y) = mk (u ++ x ++ [1, 0, 1] ++ y) :=
        Quot.sound (H3Rel.braid12 (u ++ x) y)
      simpa only [List.append_assoc] using h'
    | braid23 x y =>
      have h' : mk (u ++ x ++ [1, 2, 1, 2, 1] ++ y) = mk (u ++ x ++ [2, 1, 2, 1, 2] ++ y) :=
        Quot.sound (H3Rel.braid23 (u ++ x) y)
      simpa only [List.append_assoc] using h'
  let f : H3Coxeter → H3Coxeter :=
    Quot.lift (fun ws => mk (u ++ ws)) (fun _ _ hr => liftPre hr)
  exact congrArg f h

theorem eq_append_right (v : List Gen) {xs ys : List Gen} (h : mk xs = mk ys) :
    mk (xs ++ v) = mk (ys ++ v) := by
  have liftPost : ∀ {p q : List Gen}, H3Rel p q → mk (p ++ v) = mk (q ++ v) := by
    intro p q hr
    cases hr with
    | inv x y g =>
      have h' : mk (x ++ [g, g] ++ (y ++ v)) = mk (x ++ (y ++ v)) :=
        Quot.sound (H3Rel.inv x (y ++ v) g)
      simpa only [List.append_assoc] using h'
    | braid13 x y =>
      have h' : mk (x ++ [0, 2] ++ (y ++ v)) = mk (x ++ [2, 0] ++ (y ++ v)) :=
        Quot.sound (H3Rel.braid13 x (y ++ v))
      simpa only [List.append_assoc] using h'
    | braid12 x y =>
      have h' : mk (x ++ [0, 1, 0] ++ (y ++ v)) = mk (x ++ [1, 0, 1] ++ (y ++ v)) :=
        Quot.sound (H3Rel.braid12 x (y ++ v))
      simpa only [List.append_assoc] using h'
    | braid23 x y =>
      have h' : mk (x ++ [1, 2, 1, 2, 1] ++ (y ++ v)) = mk (x ++ [2, 1, 2, 1, 2] ++ (y ++ v)) :=
        Quot.sound (H3Rel.braid23 x (y ++ v))
      simpa only [List.append_assoc] using h'
  let f : H3Coxeter → H3Coxeter :=
    Quot.lift (fun ws => mk (ws ++ v)) (fun _ _ hr => liftPost hr)
  exact congrArg f h

def mul : H3Coxeter → H3Coxeter → H3Coxeter :=
  Quot.lift
    (fun u => Quot.lift (fun v => mk (u ++ v))
      (fun _ _ h => eq_append_left u (Quot.sound h)))
    (fun _ _ h => funext (Quot.ind (fun v => eq_append_right v (Quot.sound h))))

instance : Mul H3Coxeter := ⟨mul⟩
instance : One H3Coxeter := ⟨one⟩

def inv : H3Coxeter → H3Coxeter :=
  Quot.lift (fun u => mk u.reverse) (fun _ _ hr => by
    cases hr with
    | inv x y g =>
      have h' : mk (y.reverse ++ [g, g] ++ x.reverse) = mk (y.reverse ++ x.reverse) :=
        Quot.sound (H3Rel.inv y.reverse x.reverse g)
      simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.append_assoc] using h'
    | braid13 x y =>
      have h' : mk (y.reverse ++ [2, 0] ++ x.reverse) = mk (y.reverse ++ [0, 2] ++ x.reverse) :=
        (Quot.sound (H3Rel.braid13 y.reverse x.reverse)).symm
      simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.append_assoc] using h'
    | braid12 x y =>
      have h' : mk (y.reverse ++ [0, 1, 0] ++ x.reverse) = mk (y.reverse ++ [1, 0, 1] ++ x.reverse) :=
        Quot.sound (H3Rel.braid12 y.reverse x.reverse)
      simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.append_assoc] using h'
    | braid23 x y =>
      have h' : mk (y.reverse ++ [1, 2, 1, 2, 1] ++ x.reverse) = mk (y.reverse ++ [2, 1, 2, 1, 2] ++ x.reverse) :=
        Quot.sound (H3Rel.braid23 y.reverse x.reverse)
      simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.append_assoc] using h')

theorem mul_mk (u v : List Gen) : mk u * mk v = mk (u ++ v) := rfl
theorem inv_mk (u : List Gen) : inv (mk u) = mk u.reverse := rfl

theorem mul_assoc (x y z : H3Coxeter) : (x * y) * z = x * (y * z) := by
  induction x using Quot.ind with | _ u =>
  induction y using Quot.ind with | _ v =>
  induction z using Quot.ind with | _ w =>
  change mk ((u ++ v) ++ w) = mk (u ++ (v ++ w))
  rw [List.append_assoc]

theorem one_mul (x : H3Coxeter) : (1 : H3Coxeter) * x = x := by
  induction x using Quot.ind with | _ u => rfl

theorem mul_one (x : H3Coxeter) : x * (1 : H3Coxeter) = x := by
  induction x using Quot.ind with | _ u =>
  change mk (u ++ []) = mk u
  simp

private theorem mk_rev_append_eq_one (u : List Gen) : mk (u.reverse ++ u) = 1 := by
  induction u with
  | nil => rfl
  | cons g gs ih =>
    have h1 : mk ((g :: gs).reverse ++ (g :: gs)) = mk (gs.reverse ++ [g, g] ++ gs) := by
      simp [List.reverse_cons, List.append_assoc]
    rw [h1]
    have h2 : mk (gs.reverse ++ [g, g] ++ gs) = mk (gs.reverse ++ gs) :=
      Quot.sound (H3Rel.inv gs.reverse gs g)
    rw [h2, ih]

theorem inv_mul_cancel (x : H3Coxeter) : inv x * x = 1 := by
  induction x using Quot.ind with | _ u => exact mk_rev_append_eq_one u

theorem mul_inv_cancel (x : H3Coxeter) : x * inv x = 1 := by
  induction x using Quot.ind with | _ u =>
  have h : mk (u.reverse.reverse ++ u.reverse) = 1 := mk_rev_append_eq_one u.reverse
  rw [List.reverse_reverse] at h
  exact h

/-- Standard power presentation relations `(s_i)^2 = 1`, `(s_1 s_2)^3 = 1`, `(s_2 s_3)^5 = 1`, `(s_1 s_3)^2 = 1`. -/
theorem h3_power_relations :
    gen 0 * gen 0 = 1 ∧ gen 1 * gen 1 = 1 ∧ gen 2 * gen 2 = 1 ∧
    (gen 0 * gen 1) * (gen 0 * gen 1) * (gen 0 * gen 1) = 1 ∧
    (gen 1 * gen 2) * (gen 1 * gen 2) * (gen 1 * gen 2) * (gen 1 * gen 2) * (gen 1 * gen 2) = 1 ∧
    (gen 0 * gen 2) * (gen 0 * gen 2) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Quot.sound (H3Rel.inv [] [] 0)
  · exact Quot.sound (H3Rel.inv [] [] 1)
  · exact Quot.sound (H3Rel.inv [] [] 2)
  · change mk [0, 1, 0, 1, 0, 1] = mk []
    calc mk [0, 1, 0, 1, 0, 1]
        = mk [1, 0, 1, 1, 0, 1] := Quot.sound (H3Rel.braid12 [] [1, 0, 1])
      _ = mk [1, 0, 0, 1] := Quot.sound (H3Rel.inv [1, 0] [0, 1] 1)
      _ = mk [1, 1] := Quot.sound (H3Rel.inv [1] [1] 0)
      _ = mk [] := Quot.sound (H3Rel.inv [] [] 1)
  · change mk [1, 2, 1, 2, 1, 2, 1, 2, 1, 2] = mk []
    calc mk [1, 2, 1, 2, 1, 2, 1, 2, 1, 2]
        = mk [2, 1, 2, 1, 2, 2, 1, 2, 1, 2] := Quot.sound (H3Rel.braid23 [] [2, 1, 2, 1, 2])
      _ = mk [2, 1, 2, 1, 1, 2, 1, 2] := Quot.sound (H3Rel.inv [2, 1, 2, 1] [1, 2, 1, 2] 2)
      _ = mk [2, 1, 2, 2, 1, 2] := Quot.sound (H3Rel.inv [2, 1, 2] [2, 1, 2] 1)
      _ = mk [2, 1, 1, 2] := Quot.sound (H3Rel.inv [2, 1] [1, 2] 2)
      _ = mk [2, 2] := Quot.sound (H3Rel.inv [2] [2] 1)
      _ = mk [] := Quot.sound (H3Rel.inv [] [] 2)
  · change mk [0, 2, 0, 2] = mk []
    calc mk [0, 2, 0, 2]
        = mk [2, 0, 0, 2] := Quot.sound (H3Rel.braid13 [] [0, 2])
      _ = mk [2, 2] := Quot.sound (H3Rel.inv [2] [2] 0)
      _ = mk [] := Quot.sound (H3Rel.inv [] [] 2)

/-! ### Forward Map `toFin : H3Coxeter → Fin 120` -/

private theorem rmul_coxeter_chk :
    (List.range 120).all (fun i =>
      decide (rmulN (rmulN i 0) 0 = i) &&
      decide (rmulN (rmulN i 1) 1 = i) &&
      decide (rmulN (rmulN i 2) 2 = i) &&
      decide (evalFromN i [0, 2] = evalFromN i [2, 0]) &&
      decide (evalFromN i [0, 1, 0] = evalFromN i [1, 0, 1]) &&
      decide (evalFromN i [1, 2, 1, 2, 1] = evalFromN i [2, 1, 2, 1, 2])) = true := by
  decide

private theorem evalFromN_rel (u : Nat) (hu : u < 120) {xs ys : List Gen} (h : H3Rel xs ys) :
    evalFromN u (xs.map Fin.val) = evalFromN u (ys.map Fin.val) := by
  cases h with
  | inv a b g =>
    simp only [List.map_append, List.map_cons, List.map_nil, evalFromN_append]
    have hha := evalFromN_lt u (a.map Fin.val) hu (fun x hx => by
      rcases List.mem_map.mp hx with ⟨g', _, rfl⟩; exact g'.isLt)
    have hchk := checkRange _ rmul_coxeter_chk _ hha
    simp only [Bool.and_eq_true] at hchk
    have hg : rmulN (rmulN (evalFromN u (a.map Fin.val)) g.val) g.val = evalFromN u (a.map Fin.val) := by
      match g with
      | ⟨0, _⟩ => exact of_decide_eq_true hchk.1.1.1.1.1
      | ⟨1, _⟩ => exact of_decide_eq_true hchk.1.1.1.1.2
      | ⟨2, _⟩ => exact of_decide_eq_true hchk.1.1.1.2
    change evalFromN (rmulN (rmulN (evalFromN u (a.map Fin.val)) g.val) g.val) (b.map Fin.val) =
           evalFromN (evalFromN u (a.map Fin.val)) (b.map Fin.val)
    rw [hg]
  | braid13 a b =>
    simp only [List.map_append, List.map_cons, List.map_nil, evalFromN_append]
    have hha := evalFromN_lt u (a.map Fin.val) hu (fun x hx => by
      rcases List.mem_map.mp hx with ⟨g', _, rfl⟩; exact g'.isLt)
    have hchk := checkRange _ rmul_coxeter_chk _ hha
    simp only [Bool.and_eq_true] at hchk
    have hb : evalFromN (evalFromN u (a.map Fin.val)) [0, 2] =
              evalFromN (evalFromN u (a.map Fin.val)) [2, 0] := of_decide_eq_true hchk.1.1.2
    change evalFromN (evalFromN (evalFromN u (a.map Fin.val)) [0, 2]) (b.map Fin.val) =
           evalFromN (evalFromN (evalFromN u (a.map Fin.val)) [2, 0]) (b.map Fin.val)
    rw [hb]
  | braid12 a b =>
    simp only [List.map_append, List.map_cons, List.map_nil, evalFromN_append]
    have hha := evalFromN_lt u (a.map Fin.val) hu (fun x hx => by
      rcases List.mem_map.mp hx with ⟨g', _, rfl⟩; exact g'.isLt)
    have hchk := checkRange _ rmul_coxeter_chk _ hha
    simp only [Bool.and_eq_true] at hchk
    have hb : evalFromN (evalFromN u (a.map Fin.val)) [0, 1, 0] =
              evalFromN (evalFromN u (a.map Fin.val)) [1, 0, 1] := of_decide_eq_true hchk.1.2
    change evalFromN (evalFromN (evalFromN u (a.map Fin.val)) [0, 1, 0]) (b.map Fin.val) =
           evalFromN (evalFromN (evalFromN u (a.map Fin.val)) [1, 0, 1]) (b.map Fin.val)
    rw [hb]
  | braid23 a b =>
    simp only [List.map_append, List.map_cons, List.map_nil, evalFromN_append]
    have hha := evalFromN_lt u (a.map Fin.val) hu (fun x hx => by
      rcases List.mem_map.mp hx with ⟨g', _, rfl⟩; exact g'.isLt)
    have hchk := checkRange _ rmul_coxeter_chk _ hha
    simp only [Bool.and_eq_true] at hchk
    have hb : evalFromN (evalFromN u (a.map Fin.val)) [1, 2, 1, 2, 1] =
              evalFromN (evalFromN u (a.map Fin.val)) [2, 1, 2, 1, 2] := of_decide_eq_true hchk.2
    change evalFromN (evalFromN (evalFromN u (a.map Fin.val)) [1, 2, 1, 2, 1]) (b.map Fin.val) =
           evalFromN (evalFromN (evalFromN u (a.map Fin.val)) [2, 1, 2, 1, 2]) (b.map Fin.val)
    rw [hb]

def toFin : H3Coxeter → Fin 120 :=
  Quot.lift
    (fun ws => ⟨evalWordN (ws.map Fin.val),
      evalFromN_lt 0 _ (by decide) (fun x hx => by
        rcases List.mem_map.mp hx with ⟨g, _, rfl⟩; exact g.isLt)⟩)
    (fun _ _ hr => Fin.ext (evalFromN_rel 0 (by decide) hr))

theorem toFin_mk (ws : List Gen) : (toFin (mk ws)).val = evalWordN (ws.map Fin.val) := rfl

/-! ### Backward Map `fromFin : Fin 120 → H3Coxeter` via Braid Rewrite Certificates -/

def toGen (n : Nat) : Gen :=
  match n with
  | 0 => 0
  | 1 => 1
  | _ => 2

def repG (i : Nat) : List Gen := (repN i).map toGen

def fromFin (i : Fin 120) : H3Coxeter := mk (repG i.val)

private def ruleLHS : Nat → List Gen
  | 0 => [0, 2]
  | 1 => [2, 0]
  | 2 => [0, 1, 0]
  | 3 => [1, 0, 1]
  | 4 => [1, 2, 1, 2, 1]
  | _ => [2, 1, 2, 1, 2]

private def ruleRHS : Nat → List Gen
  | 0 => [2, 0]
  | 1 => [0, 2]
  | 2 => [1, 0, 1]
  | 3 => [0, 1, 0]
  | 4 => [2, 1, 2, 1, 2]
  | _ => [1, 2, 1, 2, 1]

private theorem mk_rule (r : Nat) (u v : List Gen) :
    mk (u ++ ruleLHS r ++ v) = mk (u ++ ruleRHS r ++ v) := by
  match r with
  | 0 => exact Quot.sound (H3Rel.braid13 u v)
  | 1 => exact (Quot.sound (H3Rel.braid13 u v)).symm
  | 2 => exact Quot.sound (H3Rel.braid12 u v)
  | 3 => exact (Quot.sound (H3Rel.braid12 u v)).symm
  | 4 => exact Quot.sound (H3Rel.braid23 u v)
  | r' + 5 => exact (Quot.sound (H3Rel.braid23 u v)).symm

/-- Apply one braid step `(ruleId, pos)` to a word, returning `none` if invalid. -/
private def applyStep (w : List Gen) (step : Nat × Nat) : Option (List Gen) :=
  let (r, pos) := step
  let lhs := ruleLHS r
  let rhs := ruleRHS r
  let pre := w.take pos
  let rest := w.drop pos
  if rest.take lhs.length == lhs then
    some (pre ++ rhs ++ rest.drop lhs.length)
  else
    none

private theorem applyStep_sound {w w' : List Gen} {step : Nat × Nat}
    (h : applyStep w step = some w') : mk w = mk w' := by
  rcases step with ⟨r, pos⟩
  simp only [applyStep] at h
  split at h
  · rename_i hmatch
    injection h with hw'
    subst hw'
    have htake : (w.drop pos).take (ruleLHS r).length = ruleLHS r := eq_of_beq hmatch
    have hw : w = w.take pos ++ ruleLHS r ++ (w.drop pos).drop (ruleLHS r).length := by
      have h1 : (w.drop pos).take (ruleLHS r).length ++ (w.drop pos).drop (ruleLHS r).length = w.drop pos :=
        List.take_append_drop _ _
      rw [htake] at h1
      rw [List.append_assoc, h1, List.take_append_drop]
    calc mk w
        = mk (w.take pos ++ ruleLHS r ++ (w.drop pos).drop (ruleLHS r).length) := congrArg mk hw
      _ = mk (w.take pos ++ ruleRHS r ++ (w.drop pos).drop (ruleLHS r).length) :=
          mk_rule r (w.take pos) ((w.drop pos).drop (ruleLHS r).length)
  · cases h

private def checkChain : List Gen → List (Nat × Nat) → List Gen → Bool
  | cur, [], target => cur == target
  | cur, s :: ss, target =>
    match applyStep cur s with
    | some nxt => checkChain nxt ss target
    | none => false

private theorem checkChain_sound (cur : List Gen) (steps : List (Nat × Nat)) (target : List Gen)
    (h : checkChain cur steps target = true) : mk cur = mk target := by
  induction steps generalizing cur with
  | nil =>
    simp only [checkChain] at h
    exact congrArg mk (eq_of_beq h)
  | cons s ss ih =>
    simp only [checkChain] at h
    cases hs : applyStep cur s with
    | none => simp [hs] at h
    | some nxt =>
      simp [hs] at h
      exact (applyStep_sound hs).trans (ih nxt h)

/-- 396-step braid rewrite certificate covering all `120 × 3 = 360` right multiplications. -/
private def transCert (idx : Nat) : Bool × List (Nat × Nat) :=
  if idx < 180 then
    if idx < 90 then
      if idx < 45 then
        if idx < 22 then
          if idx < 11 then
            if idx < 5 then
              if idx < 2 then
                (if idx < 1 then (false, []) else (false, []))
              else
                (if idx < 3 then (false, []) else (if idx < 4 then (true, []) else (false, [])))
            else
              if idx < 8 then
                (if idx < 6 then (false, []) else (if idx < 7 then (false, []) else (true, [])))
              else
                (if idx < 9 then (false, []) else (if idx < 10 then (false, [(1, 0)]) else (false, [])))
          else
            if idx < 16 then
              if idx < 13 then
                (if idx < 12 then (true, []) else (false, []))
              else
                (if idx < 14 then (true, []) else (if idx < 15 then (false, []) else (true, [(0, 0)])))
            else
              if idx < 19 then
                (if idx < 17 then (false, []) else (if idx < 18 then (true, []) else (true, [])))
              else
                (if idx < 20 then (false, [(3, 0)]) else (if idx < 21 then (false, []) else (false, [(1, 1)])))
        else
          if idx < 33 then
            if idx < 27 then
              if idx < 24 then
                (if idx < 23 then (false, []) else (true, []))
              else
                (if idx < 25 then (false, []) else (if idx < 26 then (true, []) else (false, [])))
            else
              if idx < 30 then
                (if idx < 28 then (true, []) else (if idx < 29 then (true, [(2, 0)]) else (false, [])))
              else
                (if idx < 31 then (false, [(1, 2)]) else (if idx < 32 then (false, []) else (true, [])))
          else
            if idx < 39 then
              if idx < 36 then
                (if idx < 34 then (false, []) else (if idx < 35 then (true, []) else (false, [])))
              else
                (if idx < 37 then (true, [(0, 1)]) else (if idx < 38 then (false, []) else (true, [])))
            else
              if idx < 42 then
                (if idx < 40 then (false, []) else (if idx < 41 then (true, []) else (false, [])))
              else
                (if idx < 43 then (true, []) else (if idx < 44 then (false, [(3, 1), (1, 0)]) else (false, [])))
      else
        if idx < 67 then
          if idx < 56 then
            if idx < 50 then
              if idx < 47 then
                (if idx < 46 then (false, [(1, 2)]) else (false, []))
              else
                (if idx < 48 then (true, []) else (if idx < 49 then (true, [(0, 2)]) else (false, [])))
            else
              if idx < 53 then
                (if idx < 51 then (true, []) else (if idx < 52 then (false, []) else (true, [])))
              else
                (if idx < 54 then (false, []) else (if idx < 55 then (true, []) else (true, [(0, 0), (2, 1)])))
          else
            if idx < 61 then
              if idx < 58 then
                (if idx < 57 then (false, []) else (false, [(1, 3)]))
              else
                (if idx < 59 then (false, []) else (if idx < 60 then (true, []) else (false, [])))
            else
              if idx < 64 then
                (if idx < 62 then (true, []) else (if idx < 63 then (false, []) else (true, [])))
              else
                (if idx < 65 then (false, [(3, 2), (1, 1)]) else (if idx < 66 then (false, []) else (false, [(1, 3)])))
        else
          if idx < 78 then
            if idx < 72 then
              if idx < 69 then
                (if idx < 68 then (false, []) else (true, []))
              else
                (if idx < 70 then (true, [(0, 2)]) else (if idx < 71 then (false, []) else (true, [])))
            else
              if idx < 75 then
                (if idx < 73 then (false, []) else (if idx < 74 then (true, []) else (false, [(5, 0)])))
              else
                (if idx < 76 then (false, []) else (if idx < 77 then (true, []) else (false, [])))
          else
            if idx < 84 then
              if idx < 81 then
                (if idx < 79 then (true, []) else (if idx < 80 then (false, [(3, 3), (1, 2)]) else (false, [])))
              else
                (if idx < 82 then (false, [(1, 4)]) else (if idx < 83 then (false, []) else (true, [])))
            else
              if idx < 87 then
                (if idx < 85 then (true, [(0, 3)]) else (if idx < 86 then (false, []) else (true, [])))
              else
                (if idx < 88 then (false, []) else (if idx < 89 then (true, []) else (false, [(5, 1)])))
    else
      if idx < 135 then
        if idx < 112 then
          if idx < 101 then
            if idx < 95 then
              if idx < 92 then
                (if idx < 91 then (true, []) else (true, [(0, 1), (2, 2)]))
              else
                (if idx < 93 then (false, []) else (if idx < 94 then (false, [(1, 4)]) else (false, [])))
            else
              if idx < 98 then
                (if idx < 96 then (true, []) else (if idx < 97 then (true, [(0, 3)]) else (false, [])))
              else
                (if idx < 99 then (true, []) else (if idx < 100 then (false, []) else (true, [])))
          else
            if idx < 106 then
              if idx < 103 then
                (if idx < 102 then (true, [(4, 0)]) else (false, []))
              else
                (if idx < 104 then (true, []) else (if idx < 105 then (false, []) else (true, [])))
            else
              if idx < 109 then
                (if idx < 107 then (false, [(3, 3), (1, 2)]) else (if idx < 108 then (false, [(0, 4), (5, 0)]) else (true, [])))
              else
                (if idx < 110 then (true, [(0, 2), (2, 3)]) else (if idx < 111 then (false, []) else (false, [(1, 5)])))
        else
          if idx < 123 then
            if idx < 117 then
              if idx < 114 then
                (if idx < 113 then (false, []) else (true, []))
              else
                (if idx < 115 then (true, [(0, 4)]) else (if idx < 116 then (false, []) else (true, [])))
            else
              if idx < 120 then
                (if idx < 118 then (false, []) else (if idx < 119 then (true, []) else (true, [(4, 1)])))
              else
                (if idx < 121 then (false, []) else (if idx < 122 then (true, []) else (false, [])))
          else
            if idx < 129 then
              if idx < 126 then
                (if idx < 124 then (true, []) else (if idx < 125 then (false, [(3, 4), (1, 3)]) else (false, [(0, 5), (5, 1)])))
              else
                (if idx < 127 then (true, [(0, 4)]) else (if idx < 128 then (false, []) else (true, [])))
            else
              if idx < 132 then
                (if idx < 130 then (false, []) else (if idx < 131 then (true, []) else (false, [(5, 2), (3, 0)])))
              else
                (if idx < 133 then (false, []) else (if idx < 134 then (true, []) else (false, [])))
      else
        if idx < 157 then
          if idx < 146 then
            if idx < 140 then
              if idx < 137 then
                (if idx < 136 then (true, []) else (false, [(3, 4), (1, 3)]))
              else
                (if idx < 138 then (true, [(4, 0), (1, 4)]) else (if idx < 139 then (true, []) else (true, [(0, 2), (2, 3)])))
            else
              if idx < 143 then
                (if idx < 141 then (false, []) else (if idx < 142 then (false, [(1, 5)]) else (false, [])))
              else
                (if idx < 144 then (true, []) else (if idx < 145 then (true, [(0, 5)]) else (false, [])))
          else
            if idx < 151 then
              if idx < 148 then
                (if idx < 147 then (true, []) else (false, []))
              else
                (if idx < 149 then (true, []) else (if idx < 150 then (true, [(2, 0), (4, 2)]) else (false, [])))
            else
              if idx < 154 then
                (if idx < 152 then (true, []) else (if idx < 153 then (false, []) else (true, [])))
              else
                (if idx < 155 then (false, [(3, 5), (1, 4)]) else (if idx < 156 then (true, [(4, 1), (1, 5)]) else (true, [])))
        else
          if idx < 168 then
            if idx < 162 then
              if idx < 159 then
                (if idx < 158 then (true, [(0, 3), (2, 4)]) else (false, []))
              else
                (if idx < 160 then (false, [(1, 6)]) else (if idx < 161 then (false, []) else (true, [])))
            else
              if idx < 165 then
                (if idx < 163 then (false, []) else (if idx < 164 then (true, []) else (false, [])))
              else
                (if idx < 166 then (true, []) else (if idx < 167 then (false, [(3, 5), (1, 4)]) else (false, [(0, 6), (5, 2), (3, 0)])))
          else
            if idx < 174 then
              if idx < 171 then
                (if idx < 169 then (true, []) else (if idx < 170 then (true, [(0, 3), (2, 4)]) else (false, [])))
              else
                (if idx < 172 then (false, [(1, 6)]) else (if idx < 173 then (false, []) else (true, [])))
            else
              if idx < 177 then
                (if idx < 175 then (true, [(0, 5)]) else (if idx < 176 then (false, []) else (true, [])))
              else
                (if idx < 178 then (false, []) else (if idx < 179 then (true, []) else (false, [(5, 3), (3, 1), (1, 0)])))
  else
    if idx < 270 then
      if idx < 225 then
        if idx < 202 then
          if idx < 191 then
            if idx < 185 then
              if idx < 182 then
                (if idx < 181 then (false, []) else (true, []))
              else
                (if idx < 183 then (false, []) else (if idx < 184 then (true, []) else (false, [(3, 6), (1, 5)])))
            else
              if idx < 188 then
                (if idx < 186 then (true, [(2, 0), (4, 2), (1, 6)]) else (if idx < 187 then (true, []) else (true, [(0, 4), (2, 5)])))
              else
                (if idx < 189 then (false, []) else (if idx < 190 then (false, [(1, 7)]) else (false, [])))
          else
            if idx < 196 then
              if idx < 193 then
                (if idx < 192 then (true, []) else (true, [(0, 6)]))
              else
                (if idx < 194 then (false, []) else (if idx < 195 then (true, []) else (false, [])))
            else
              if idx < 199 then
                (if idx < 197 then (true, []) else (if idx < 198 then (true, [(0, 0), (2, 1), (4, 3)]) else (true, [])))
              else
                (if idx < 200 then (true, [(0, 4), (2, 5)]) else (if idx < 201 then (false, []) else (false, [(1, 7)])))
        else
          if idx < 213 then
            if idx < 207 then
              if idx < 204 then
                (if idx < 203 then (false, []) else (true, []))
              else
                (if idx < 205 then (true, [(0, 6)]) else (if idx < 206 then (false, []) else (true, [])))
            else
              if idx < 210 then
                (if idx < 208 then (false, []) else (if idx < 209 then (true, []) else (false, [(5, 4), (3, 2), (1, 1)])))
              else
                (if idx < 211 then (false, []) else (if idx < 212 then (true, []) else (false, [])))
          else
            if idx < 219 then
              if idx < 216 then
                (if idx < 214 then (true, []) else (if idx < 215 then (false, [(3, 6), (1, 5)]) else (false, [(0, 7), (5, 3), (3, 1), (1, 0)])))
              else
                (if idx < 217 then (true, []) else (if idx < 218 then (true, [(0, 5), (2, 6)]) else (false, [])))
            else
              if idx < 222 then
                (if idx < 220 then (false, [(1, 8)]) else (if idx < 221 then (false, []) else (true, [])))
              else
                (if idx < 223 then (true, [(0, 7)]) else (if idx < 224 then (false, []) else (true, [])))
      else
        if idx < 247 then
          if idx < 236 then
            if idx < 230 then
              if idx < 227 then
                (if idx < 226 then (false, []) else (true, []))
              else
                (if idx < 228 then (false, [(5, 5), (3, 3), (1, 2)]) else (if idx < 229 then (false, []) else (true, [])))
            else
              if idx < 233 then
                (if idx < 231 then (false, []) else (if idx < 232 then (true, []) else (false, [(3, 7), (1, 6)])))
              else
                (if idx < 234 then (true, [(0, 0), (2, 1), (4, 3), (1, 7)]) else (if idx < 235 then (true, [(0, 7)]) else (false, [])))
          else
            if idx < 241 then
              if idx < 238 then
                (if idx < 237 then (true, []) else (false, []))
              else
                (if idx < 239 then (true, []) else (if idx < 240 then (true, [(0, 1), (2, 2), (4, 4)]) else (false, [])))
            else
              if idx < 244 then
                (if idx < 242 then (true, []) else (if idx < 243 then (false, []) else (true, [])))
              else
                (if idx < 245 then (false, [(3, 7), (1, 6)]) else (if idx < 246 then (false, [(0, 8), (5, 4), (3, 2), (1, 1)]) else (true, [])))
        else
          if idx < 258 then
            if idx < 252 then
              if idx < 249 then
                (if idx < 248 then (true, [(0, 5), (2, 6)]) else (false, []))
              else
                (if idx < 250 then (false, [(1, 8)]) else (if idx < 251 then (false, [(0, 2), (2, 3), (4, 5), (0, 4), (5, 0), (3, 4), (1, 3)]) else (true, [])))
            else
              if idx < 255 then
                (if idx < 253 then (true, [(0, 8)]) else (if idx < 254 then (false, []) else (true, [])))
              else
                (if idx < 256 then (false, []) else (if idx < 257 then (true, []) else (true, [(0, 2), (2, 3), (4, 5)])))
          else
            if idx < 264 then
              if idx < 261 then
                (if idx < 259 then (false, []) else (if idx < 260 then (true, []) else (false, [])))
              else
                (if idx < 262 then (true, []) else (if idx < 263 then (false, [(3, 8), (1, 7)]) else (false, [(0, 9), (5, 5), (3, 3), (1, 2)])))
            else
              if idx < 267 then
                (if idx < 265 then (true, []) else (if idx < 266 then (true, [(0, 6), (2, 7)]) else (false, [])))
              else
                (if idx < 268 then (false, [(1, 9)]) else (if idx < 269 then (false, [(0, 3), (2, 4), (4, 6), (0, 5), (5, 1), (3, 5), (1, 4)]) else (true, [])))
    else
      if idx < 315 then
        if idx < 292 then
          if idx < 281 then
            if idx < 275 then
              if idx < 272 then
                (if idx < 271 then (false, []) else (true, []))
              else
                (if idx < 273 then (false, []) else (if idx < 274 then (true, []) else (false, [(3, 8), (1, 7)])))
            else
              if idx < 278 then
                (if idx < 276 then (true, [(0, 1), (2, 2), (4, 4), (1, 8)]) else (if idx < 277 then (true, []) else (true, [(0, 6), (2, 7)])))
              else
                (if idx < 279 then (false, []) else (if idx < 280 then (false, [(1, 9)]) else (true, [(0, 3), (2, 4), (4, 0), (1, 4), (5, 5), (3, 3), (1, 2)])))
          else
            if idx < 286 then
              if idx < 283 then
                (if idx < 282 then (true, []) else (true, [(0, 8)]))
              else
                (if idx < 284 then (false, []) else (if idx < 285 then (true, []) else (false, [])))
            else
              if idx < 289 then
                (if idx < 287 then (true, []) else (if idx < 288 then (false, []) else (true, [])))
              else
                (if idx < 290 then (false, [(3, 9), (1, 8)]) else (if idx < 291 then (true, [(0, 2), (2, 3), (4, 5), (1, 9)]) else (true, [])))
        else
          if idx < 303 then
            if idx < 297 then
              if idx < 294 then
                (if idx < 293 then (true, [(0, 7), (2, 8)]) else (false, []))
              else
                (if idx < 295 then (false, [(1, 10)]) else (if idx < 296 then (true, [(0, 4), (2, 5), (4, 1), (1, 5), (5, 6), (3, 4), (1, 3)]) else (true, [])))
            else
              if idx < 300 then
                (if idx < 298 then (true, [(0, 9)]) else (if idx < 299 then (false, []) else (true, [])))
              else
                (if idx < 301 then (true, []) else (if idx < 302 then (true, [(0, 7), (2, 8)]) else (false, [])))
          else
            if idx < 309 then
              if idx < 306 then
                (if idx < 304 then (false, [(1, 10)]) else (if idx < 305 then (false, [(0, 4), (2, 5), (4, 7), (0, 6), (5, 2), (3, 0), (3, 6), (1, 5)]) else (true, [])))
              else
                (if idx < 307 then (true, [(0, 9)]) else (if idx < 308 then (false, []) else (true, [])))
            else
              if idx < 312 then
                (if idx < 310 then (false, [(0, 8), (2, 9), (0, 2), (2, 3), (4, 5), (0, 4), (5, 0), (3, 4), (1, 9), (1, 3)]) else (if idx < 311 then (true, []) else (false, [])))
              else
                (if idx < 313 then (true, []) else (if idx < 314 then (true, [(0, 8), (2, 9)]) else (false, [])))
      else
        if idx < 337 then
          if idx < 326 then
            if idx < 320 then
              if idx < 317 then
                (if idx < 316 then (false, [(1, 11)]) else (true, [(0, 5), (2, 6), (2, 0), (4, 2), (1, 6), (5, 7), (3, 5), (1, 4)]))
              else
                (if idx < 318 then (true, []) else (if idx < 319 then (true, [(0, 10)]) else (false, [])))
            else
              if idx < 323 then
                (if idx < 321 then (true, []) else (if idx < 322 then (false, [(0, 3), (0, 9), (2, 10), (2, 4), (4, 6), (0, 5), (5, 1), (3, 5), (1, 10), (1, 4)]) else (true, [])))
              else
                (if idx < 324 then (false, []) else (if idx < 325 then (true, [(0, 10)]) else (false, [])))
          else
            if idx < 331 then
              if idx < 328 then
                (if idx < 327 then (true, []) else (true, [(0, 3), (0, 9), (2, 4), (4, 0), (1, 4), (5, 5), (3, 3), (3, 9), (1, 8), (1, 2)]))
              else
                (if idx < 329 then (true, []) else (if idx < 330 then (false, []) else (false, [(0, 2), (0, 8), (1, 11), (2, 9), (2, 3), (4, 5), (0, 4), (5, 0), (3, 4), (1, 9), (1, 3)])))
            else
              if idx < 334 then
                (if idx < 332 then (false, [(0, 5), (2, 6), (4, 8), (0, 7), (5, 3), (3, 1), (3, 7), (1, 6), (1, 0)]) else (if idx < 333 then (true, []) else (true, [(0, 11)])))
              else
                (if idx < 335 then (false, []) else (if idx < 336 then (true, []) else (true, [(0, 4), (0, 10), (2, 5), (4, 1), (1, 5), (5, 6), (3, 4), (3, 10), (1, 9), (1, 3)])))
        else
          if idx < 348 then
            if idx < 342 then
              if idx < 339 then
                (if idx < 338 then (true, []) else (false, []))
              else
                (if idx < 340 then (false, [(0, 3), (0, 9), (1, 12), (2, 10), (2, 4), (4, 6), (0, 5), (5, 1), (3, 5), (1, 10), (1, 4)]) else (if idx < 341 then (true, [(0, 0), (0, 6), (2, 7), (2, 1), (4, 3), (1, 7), (5, 8), (3, 6), (1, 5)]) else (true, [])))
            else
              if idx < 345 then
                (if idx < 343 then (false, [(0, 4), (0, 10), (2, 5), (2, 11), (4, 7), (0, 6), (1, 11), (5, 2), (3, 0), (3, 6), (1, 5)]) else (if idx < 344 then (true, []) else (false, [])))
              else
                (if idx < 346 then (true, [(0, 3), (0, 9), (2, 4), (4, 0), (1, 4), (5, 5), (3, 3), (3, 9), (0, 11), (1, 8), (1, 2)]) else (if idx < 347 then (false, [(0, 6), (2, 7), (4, 9), (0, 8), (5, 4), (3, 2), (3, 8), (1, 7), (1, 1)]) else (true, [])))
          else
            if idx < 354 then
              if idx < 351 then
                (if idx < 349 then (true, [(0, 5), (2, 6), (2, 0), (4, 2), (0, 11), (1, 6), (5, 7), (3, 11), (3, 5), (1, 10), (1, 4)]) else (if idx < 350 then (true, []) else (false, [])))
              else
                (if idx < 352 then (true, [(0, 4), (0, 10), (2, 5), (4, 1), (1, 5), (5, 6), (3, 4), (3, 10), (0, 12), (1, 9), (1, 3)]) else (if idx < 353 then (false, [(0, 7), (2, 8), (4, 10), (0, 9), (5, 5), (3, 3), (3, 9), (1, 8), (1, 2)]) else (true, [])))
            else
              if idx < 357 then
                (if idx < 355 then (false, [(0, 10), (1, 13), (2, 11), (0, 4), (2, 5), (4, 7), (0, 6), (5, 2), (3, 6), (3, 0), (1, 11), (1, 5)]) else (if idx < 356 then (true, [(0, 1), (0, 7), (2, 8), (2, 2), (4, 4), (1, 8), (5, 9), (3, 7), (1, 6)]) else (true, [])))
              else
                (if idx < 358 then (true, [(0, 5), (0, 11), (2, 0), (2, 6), (4, 2), (1, 6), (5, 7), (3, 5), (1, 4), (3, 11), (0, 13), (1, 10)]) else (if idx < 359 then (true, [(0, 2), (0, 8), (2, 9), (2, 3), (4, 5), (1, 9), (5, 10), (3, 8), (1, 7)]) else (true, [])))

private def checkTrans (i g : Nat) : Bool :=
  let (isDel, steps) := transCert (3 * i + g)
  let j := rmulN i g
  let gg := toGen g
  if isDel then
    checkChain (repG i) steps (repG j ++ [gg])
  else
    checkChain (repG i ++ [gg]) steps (repG j)

private theorem all_trans_chk :
    (List.range 120).all (fun i =>
      (List.range 3).all (fun g => checkTrans i g)) = true := by
  decide

private theorem mk_repG_snoc (i : Nat) (g : Gen) (hi : i < 120) :
    mk (repG i ++ [g]) = mk (repG (rmulN i g.val)) := by
  have h := checkRange2 _ all_trans_chk i g.val hi g.isLt
  simp only [checkTrans] at h
  have hgen : toGen g.val = g := by
    match g with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  rw [hgen] at h
  cases hd : (transCert (3 * i + g.val)).1 <;> simp [hd] at h
  · exact checkChain_sound _ _ _ h
  · have hchain := checkChain_sound _ _ _ h
    calc mk (repG i ++ [g])
        = mk (repG i) * mk [g] := rfl
      _ = mk (repG (rmulN i g.val) ++ [g]) * mk [g] := by
          exact congrArg (· * mk [g]) hchain
      _ = mk (repG (rmulN i g.val) ++ [g, g] ++ []) := by
          change mk ((repG (rmulN i g.val) ++ [g]) ++ [g]) = _
          simp [List.append_assoc]
      _ = mk (repG (rmulN i g.val) ++ []) :=
          Quot.sound (H3Rel.inv (repG (rmulN i g.val)) [] g)
      _ = mk (repG (rmulN i g.val)) := by simp

private theorem mk_from_append (u : Nat) (ws : List Gen) (hu : u < 120) :
    mk (repG u ++ ws) = mk (repG (evalFromN u (ws.map Fin.val))) := by
  induction ws generalizing u with
  | nil => simp [evalFromN]
  | cons g gs ih =>
    have h1 : mk (repG u ++ g :: gs) = mk (repG u ++ [g]) * mk gs := by
      change mk (repG u ++ g :: gs) = mk ((repG u ++ [g]) ++ gs)
      simp [List.append_assoc]
    rw [h1, mk_repG_snoc u g hu]
    change mk (repG (rmulN u g.val) ++ gs) = _
    exact ih (rmulN u g.val) (rmulN_lt u g.val hu g.isLt)

theorem fromFin_toFin (w : H3Coxeter) : fromFin (toFin w) = w := by
  induction w using Quot.ind with | _ ws =>
  change mk (repG (evalWordN (ws.map Fin.val))) = mk ws
  have h := mk_from_append 0 ws (by decide)
  have hrep0 : repG 0 = [] := by decide
  rw [hrep0, List.nil_append] at h
  exact h.symm

private theorem map_val_toGen_chk :
    (List.range 120).all (fun i =>
      decide ((repG i).map Fin.val = repN i)) = true := by
  decide

theorem toFin_fromFin (i : Fin 120) : toFin (fromFin i) = i := by
  apply Fin.ext
  change evalWordN ((repG i.val).map Fin.val) = i.val
  rw [of_decide_eq_true (checkRange _ map_val_toGen_chk i.val i.isLt)]
  exact evalWordN_repN i.val i.isLt

/-- **Exact group isomorphism** `W(H_3) ≃ Fin 120` (with multiplication `mulN`, inverse `invN`). -/
theorem toFin_one : (toFin 1).val = 0 := rfl

theorem toFin_mul (x y : H3Coxeter) :
    (toFin (x * y)).val = mulN (toFin x).val (toFin y).val := by
  induction x using Quot.ind with | _ u =>
  induction y using Quot.ind with | _ v =>
  have h1 : (toFin (mk u * mk v)).val = evalFromN (evalWordN (u.map Fin.val)) (v.map Fin.val) := by
    simp only [mul_mk, toFin_mk, evalWordN, List.map_append, evalFromN_append]
  change (toFin (mk u * mk v)).val = mulN (toFin (mk u)).val (toFin (mk v)).val
  have hy := fromFin_toFin (mk v)
  have h2 := congrArg (fun z => (toFin (mk u * z)).val) hy
  simp only [fromFin] at h2
  have h3 : (toFin (mk u * mk (repG (toFin (mk v)).val))).val =
            evalFromN (evalWordN (u.map Fin.val)) ((repG (toFin (mk v)).val).map Fin.val) := by
    simp only [mul_mk, toFin_mk, evalWordN, List.map_append, evalFromN_append]
  rw [h3, of_decide_eq_true (checkRange _ map_val_toGen_chk (toFin (mk v)).val (toFin (mk v)).isLt)] at h2
  exact h2.symm

theorem toFin_inv (x : H3Coxeter) : (toFin (inv x)).val = invN (toFin x).val := by
  have hx := congrArg (fun z => (toFin z).val) (mul_inv_cancel x)
  rw [toFin_mul, toFin_one] at hx
  have h1 := mulN_inv_left (toFin x).val (toFin x).isLt
  have hmat := congrArg matN hx
  rw [matN_mulN _ _ (toFin x).isLt (toFin (inv x)).isLt] at hmat
  have hm := congrArg (fun A => matN (invN (toFin x).val) * A) hmat
  rw [← mat_mul_assoc, ← matN_mulN _ _ (invN_lt _ (toFin x).isLt) (toFin x).isLt, h1] at hm
  have hm0 : matN 0 = Mat3.id := by decide
  rw [hm0, mat_id_mul, mat_mul_id] at hm
  exact matN_injective (toFin (inv x)).isLt (invN_lt _ (toFin x).isLt) hm

theorem toFin_bijective :
    (∀ x y : H3Coxeter, toFin x = toFin y → x = y) ∧
    (∀ i : Fin 120, ∃ x : H3Coxeter, toFin x = i) := by
  refine ⟨fun x y h => ?_, fun i => ⟨fromFin i, toFin_fromFin i⟩⟩
  calc x = fromFin (toFin x) := (fromFin_toFin x).symm
    _ = fromFin (toFin y) := congrArg fromFin h
    _ = y := fromFin_toFin y

theorem toFin_eq_iff (x y : H3Coxeter) : x = y ↔ (toFin x).val = (toFin y).val := by
  constructor
  · intro h; rw [h]
  · intro h; exact toFin_bijective.1 x y (Fin.ext h)

/-- Summary theorem: `toFin` is a group isomorphism `H3Coxeter ≃ Fin 120` matching `Mat3`. -/
theorem h3_presentation_equiv :
    ((∀ x y : H3Coxeter, toFin x = toFin y → x = y) ∧
     (∀ i : Fin 120, ∃ x : H3Coxeter, toFin x = i)) ∧
    (∀ x y, (toFin (x * y)).val = mulN (toFin x).val (toFin y).val) ∧
    (∀ x, (toFin (inv x)).val = invN (toFin x).val) ∧
    (∀ ws : List Gen, matN (toFin (mk ws)).val = evalMat (ws.map Fin.val)) :=
  ⟨toFin_bijective, toFin_mul, toFin_inv,
   fun ws => matN_evalWord (ws.map Fin.val) (fun x hx => by
     rcases List.mem_map.mp hx with ⟨g, _, rfl⟩; exact g.isLt)⟩

end H3Coxeter

namespace H3Coxeter

/-! ## Section 5: Exact Coxeter Word Length in `H3Coxeter` -/

private theorem lenN_step_chk :
    lenN 0 = 0 ∧
    (List.range 120).all (fun i =>
      (List.range 3).all (fun g => decide (lenN (rmulN i g) ≤ lenN i + 1))) = true := by
  decide

private theorem lenN_evalFrom_le (u : Nat) (ws : List Nat) (hu : u < 120)
    (hws : ∀ g ∈ ws, g < 3) :
    lenN (evalFromN u ws) ≤ lenN u + ws.length := by
  induction ws generalizing u with
  | nil => simp [evalFromN]
  | cons g gs ih =>
    have hg := hws g (List.mem_cons_self ..)
    have h1 := ih (rmulN u g) (rmulN_lt u g hu hg) (fun x hx => hws x (List.mem_cons_of_mem _ hx))
    have hstep := of_decide_eq_true (checkRange2 _ lenN_step_chk.2 u g hu hg)
    simp only [evalFromN, List.length_cons]
    omega

/-- Coxeter length function `ℓ(w)` on the abstract Coxeter group `H3Coxeter`. -/
def hlen (w : H3Coxeter) : Nat := lenN (toFin w).val

/-- Exact specification of Coxeter minimal word length:
`w` admits a generator word of length `n`, and no shorter word represents `w`. -/
def hIsLen (w : H3Coxeter) (n : Nat) : Prop :=
  (∃ ws : List Gen, ws.length = n ∧ mk ws = w) ∧
  ∀ ws : List Gen, mk ws = w → n ≤ ws.length

/-- **Exact length theorem**: `hlen w` is literally the minimal length of a word in `{s1, s2, s3}`
representing `w` in the abstract Coxeter group `W(H_3)`. -/
theorem h3_exact_length (w : H3Coxeter) : hIsLen w (hlen w) := by
  refine ⟨⟨repG (toFin w).val, ?_, fromFin_toFin w⟩, ?_⟩
  · unfold repG hlen
    rw [List.length_map, repN_length _ (toFin w).isLt]
  · intro ws hws
    have heq : (toFin w).val = evalWordN (ws.map Fin.val) := by
      rw [← hws]; rfl
    unfold hlen
    rw [heq, evalWordN]
    have hle := lenN_evalFrom_le 0 (ws.map Fin.val) (by decide) (fun x hx => by
      rcases List.mem_map.mp hx with ⟨g, _, rfl⟩; exact g.isLt)
    simpa [lenN_step_chk.1] using hle

/-! ## Section 6: Hart & Rowley (2025) Definitions (Word-for-Word) -/

/-- `u` is a **prefix** of `w`: `w = uv` for some `v` with `ℓ(w) = ℓ(u) + ℓ(v)`. -/
def isPrefix (u w : H3Coxeter) : Prop :=
  ∃ v : H3Coxeter, w = u * v ∧ hlen w = hlen u + hlen v

/-- `u` is an **involution** (`o(u) = 2`, i.e. `u ≠ 1 ∧ u² = 1`). -/
def isInvolution (u : H3Coxeter) : Prop :=
  u ≠ 1 ∧ u * u = 1

/-- `u ∈ ipref(w)`: `u` is an involution prefix of `w`. -/
def isIPref (u w : H3Coxeter) : Prop :=
  isPrefix u w ∧ isInvolution u

/-- `u ∈ A(w)`: `u` is an involution prefix of `w` of maximal length. -/
def isAncestor (u w : H3Coxeter) : Prop :=
  isIPref u w ∧ ∀ v : H3Coxeter, isIPref v w → hlen v ≤ hlen u

/-- `w` has the **ancestor property** (Property 1.1): `|A(w)| = 1`. -/
def hasAncestorProperty (w : H3Coxeter) : Prop :=
  ∃ u : H3Coxeter, isAncestor u w ∧ ∀ v : H3Coxeter, isAncestor v w → v = u

/-- `as` is the **ancestor decomposition** of `w` (paper lines 58–59):
`as = [a_1, ..., a_k]` with `k ≥ 1`, `w = a_1 ⋯ a_k`, `a_i = a(a_i ⋯ a_k)` for `1 ≤ i < k`,
and `a_k` an involution. -/
def isAncestorDecomp (w : H3Coxeter) (as : List H3Coxeter) : Prop :=
  as ≠ [] ∧
  as.foldr (· * ·) 1 = w ∧
  (∀ i : Nat, i + 1 < as.length →
    ∀ h : i < as.length, isAncestor (as[i]'h) ((as.drop i).foldr (· * ·) 1)) ∧
  (∀ h : as.length - 1 < as.length, isInvolution (as[as.length - 1]'h))

/-! ### Boolean Mirror & Equivalence on `Fin 120` -/

def isInvB (u : Nat) : Bool := (u != 0) && (mulN u u == 0)

def isPrefixB (u w : Nat) : Bool :=
  lenN u + lenN (mulN (invN u) w) == lenN w

def isIPrefB (u w : Nat) : Bool := isInvB u && isPrefixB u w

theorem isInvolution_iff (u : H3Coxeter) :
    isInvolution u ↔ isInvB (toFin u).val = true := by
  simp only [isInvolution, isInvB, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq]
  rw [toFin_eq_iff u 1, toFin_eq_iff (u * u) 1, toFin_one, toFin_mul]

theorem isPrefix_iff (u w : H3Coxeter) :
    isPrefix u w ↔ isPrefixB (toFin u).val (toFin w).val = true := by
  simp only [isPrefix, isPrefixB, beq_iff_eq]
  constructor
  · rintro ⟨v, hw, hl⟩
    have hv : (toFin v).val = mulN (invN (toFin u).val) (toFin w).val := by
      have h := congrArg (fun z => (toFin (inv u * z)).val) hw
      rw [← mul_assoc, inv_mul_cancel, one_mul, toFin_mul, toFin_inv] at h
      exact h.symm
    rw [← hv]
    exact hl.symm
  · intro h
    refine ⟨inv u * w, ?_, ?_⟩
    · rw [← mul_assoc, mul_inv_cancel, one_mul]
    · unfold hlen
      rw [toFin_mul, toFin_inv]
      exact h.symm

theorem isIPref_iff (u w : H3Coxeter) :
    isIPref u w ↔ isIPrefB (toFin u).val (toFin w).val = true := by
  simp only [isIPref, isIPrefB, Bool.and_eq_true]
  exact and_congr (isPrefix_iff u w) (isInvolution_iff u) |>.trans and_comm

/-! ### Kernel Proof of the Ancestor Property for ALL 119 Non-Identity Elements of `H_3` -/

private theorem invList_complete_chk :
    (List.range 120).all (fun u =>
      if isInvB u then invList.contains u else true) = true := by
  decide

private theorem invList_sound_chk :
    invList.all (fun u => decide (u < 120) && isInvB u) = true := by
  decide

private theorem anc_chk :
    (List.range 120).all (fun w =>
      if w == 0 then true
      else
        let a := ancN w
        decide (a < 120) &&
        isIPrefB a w &&
        invList.all (fun u =>
          if isIPrefB u w then
            decide (lenN u ≤ lenN a) &&
            (if lenN u == lenN a then u == a else true)
          else true)) = true := by
  decide

theorem isAncestor_anc (w : H3Coxeter) (hw : w ≠ 1) :
    isAncestor (fromFin ⟨ancN (toFin w).val, by
      have hw0 : (toFin w).val ≠ 0 := by
        intro h; exact hw ((toFin_eq_iff w 1).mpr h)
      have hc := checkRange _ anc_chk (toFin w).val (toFin w).isLt
      simp [hw0, Bool.and_eq_true] at hc
      exact hc.1.1⟩) w := by
  have hw0 : (toFin w).val ≠ 0 := by
    intro h; exact hw ((toFin_eq_iff w 1).mpr h)
  have hc := checkRange _ anc_chk (toFin w).val (toFin w).isLt
  simp [hw0, Bool.and_eq_true] at hc
  refine ⟨?_, ?_⟩
  · rw [isIPref_iff, toFin_fromFin]
    exact hc.1.2
  · intro v hv
    have hvB := (isIPref_iff v w).mp hv
    have hinvV : isInvB (toFin v).val = true := (Bool.and_eq_true .. |>.mp hvB).1
    have hmem : (toFin v).val ∈ invList := by
      have h := checkRange _ invList_complete_chk (toFin v).val (toFin v).isLt
      simp [hinvV] at h
      exact h
    have hvu := hc.2 (toFin v).val hmem
    rw [hvB] at hvu
    unfold hlen
    rw [toFin_fromFin]
    exact hvu.elim Bool.noConfusion And.left

/-- **Conjecture 1.2 holds for `H_3`**: every non-identity element of the abstract Coxeter group
`W(H_3)` has a unique maximal-length involution prefix (`|A(w)| = 1`). -/
theorem h3_has_ancestor_property (w : H3Coxeter) (hw : w ≠ 1) :
    hasAncestorProperty w := by
  have hw0 : (toFin w).val ≠ 0 := by
    intro h; exact hw ((toFin_eq_iff w 1).mpr h)
  have hc := checkRange _ anc_chk (toFin w).val (toFin w).isLt
  simp [hw0, Bool.and_eq_true] at hc
  let aFin : Fin 120 := ⟨ancN (toFin w).val, hc.1.1⟩
  refine ⟨fromFin aFin, isAncestor_anc w hw, ?_⟩
  intro v hv
  have hvB := (isIPref_iff v w).mp hv.1
  have hinvV : isInvB (toFin v).val = true := (Bool.and_eq_true .. |>.mp hvB).1
  have hmem : (toFin v).val ∈ invList := by
    have h := checkRange _ invList_complete_chk (toFin v).val (toFin v).isLt
    simp [hinvV] at h
    exact h
  have hvu := hc.2 (toFin v).val hmem
  rw [hvB] at hvu
  have hvu' := hvu.elim Bool.noConfusion id
  have hle1 : lenN (toFin v).val ≤ lenN aFin.val := hvu'.1
  have hle2 : lenN aFin.val ≤ lenN (toFin v).val := by
    have h := hv.2 (fromFin aFin) (isAncestor_anc w hw).1
    unfold hlen at h
    rw [toFin_fromFin] at h
    exact h
  have heq_len : lenN (toFin v).val = lenN aFin.val := Nat.le_antisymm hle1 hle2
  have heq_val : (toFin v).val = aFin.val := hvu'.2.elim (fun hne => absurd heq_len hne) id
  exact toFin_bijective.1 v (fromFin aFin) (by rw [toFin_fromFin]; exact Fin.ext heq_val)

/-- Every non-identity element of `W(H_3)` has a **unique** ancestor decomposition. -/
theorem h3_ancestor_decomp_unique (w : H3Coxeter) (as bs : List H3Coxeter)
    (ha : isAncestorDecomp w as) (hb : isAncestorDecomp w bs) : as = bs := by
  induction as generalizing w bs with
  | nil => exact absurd rfl ha.1
  | cons a restA ih =>
    cases bs with
    | nil => exact absurd rfl hb.1
    | cons b restB =>
      have hwA : a * restA.foldr (· * ·) 1 = w := ha.2.1
      have hwB : b * restB.foldr (· * ·) 1 = w := hb.2.1
      have hw_ne : w ≠ 1 := by
        cases restA with
        | nil =>
          simp [mul_one] at hwA
          have hinv := ha.2.2.2 (by simp)
          simp at hinv
          rw [← hwA]; exact hinv.1
        | cons a2 as2 =>
          have hanc := ha.2.2.1 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero, List.drop_zero] at hanc
          rw [ha.2.1] at hanc
          intro hw1; subst hw1
          have h0 : hlen a = 0 := by
            rcases hanc.1.1 with ⟨v, _, hl⟩
            have : hlen (1 : H3Coxeter) = 0 := by
              unfold hlen; rw [toFin_one]; decide
            omega
          have hrep := (h3_exact_length a).1
          rcases hrep with ⟨ws, hws_len, hws_eq⟩
          rw [h0] at hws_len
          have hws_nil : ws = [] := List.eq_nil_of_length_eq_zero hws_len
          subst hws_nil
          exact hanc.1.2.1 hws_eq.symm
      -- Both `a` and `b` are ancestors of `w`!
      have hancA : isAncestor a w := by
        cases restA with
        | nil =>
          simp only [List.foldr_nil, mul_one] at hwA
          have hinv := ha.2.2.2 (by simp)
          simp at hinv
          rw [← hwA]
          refine ⟨⟨⟨1, (mul_one a).symm, by
            have : hlen (1 : H3Coxeter) = 0 := by unfold hlen; rw [toFin_one]; decide
            omega⟩, hinv⟩, ?_⟩
          intro v hv
          rcases hv.1 with ⟨u, _, hl⟩
          omega
        | cons a2 as2 =>
          have h := ha.2.2.1 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero, List.drop_zero] at h
          rw [ha.2.1] at h; exact h
      have hancB : isAncestor b w := by
        cases restB with
        | nil =>
          simp only [List.foldr_nil, mul_one] at hwB
          have hinv := hb.2.2.2 (by simp)
          simp at hinv
          rw [← hwB]
          refine ⟨⟨⟨1, (mul_one b).symm, by
            have : hlen (1 : H3Coxeter) = 0 := by unfold hlen; rw [toFin_one]; decide
            omega⟩, hinv⟩, ?_⟩
          intro v hv
          rcases hv.1 with ⟨u, _, hl⟩
          omega
        | cons b2 bs2 =>
          have h := hb.2.2.1 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero, List.drop_zero] at h
          rw [hb.2.1] at h; exact h
      rcases h3_has_ancestor_property w hw_ne with ⟨u, _, hunique⟩
      have hab : a = b := (hunique a hancA).trans (hunique b hancB).symm
      subst hab
      have hrest_eq : restA.foldr (· * ·) 1 = restB.foldr (· * ·) 1 := by
        have h := congrArg (inv a * ·) (hwA.trans hwB.symm)
        simpa [← mul_assoc, inv_mul_cancel, one_mul] using h
      cases restA with
      | nil =>
        cases restB with
        | nil => rfl
        | cons b2 bs2 =>
          exfalso
          simp at hrest_eq
          have hb2_ne : b2 ≠ 1 := by
            cases bs2 with
            | nil =>
              have hinv := hb.2.2.2 (by simp)
              simp at hinv; exact hinv.1
            | cons b3 bs3 =>
              have hanc := hb.2.2.1 1 (by simp) (by simp)
              simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero] at hanc
              intro h1; subst h1; exact hanc.1.2.1 rfl
          cases bs2 with
          | nil =>
            simp [mul_one] at hrest_eq
            exact hb2_ne hrest_eq.symm
          | cons b3 bs3 =>
            have hanc := hb.2.2.1 1 (by simp) (by simp)
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero] at hanc
            have hfold : (b2 :: b3 :: bs3).foldr (· * ·) 1 = 1 := hrest_eq.symm
            change b2.isAncestor ((b2 :: b3 :: bs3).foldr (· * ·) 1) at hanc
            rw [hfold] at hanc
            have h0 : hlen b2 = 0 := by
              rcases hanc.1.1 with ⟨v, _, hl⟩
              have : hlen (1 : H3Coxeter) = 0 := by unfold hlen; rw [toFin_one]; decide
              omega
            rcases (h3_exact_length b2).1 with ⟨ws, hws_len, hws_eq⟩
            rw [h0] at hws_len
            have hws_nil : ws = [] := List.eq_nil_of_length_eq_zero hws_len
            subst hws_nil
            exact hb2_ne hws_eq.symm
      | cons a2 as2 =>
        cases restB with
        | nil =>
          exfalso
          simp at hrest_eq
          have ha2_ne : a2 ≠ 1 := by
            cases as2 with
            | nil =>
              have hinv := ha.2.2.2 (by simp)
              simp at hinv; exact hinv.1
            | cons a3 as3 =>
              have hanc := ha.2.2.1 1 (by simp) (by simp)
              simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero] at hanc
              intro h1; subst h1; exact hanc.1.2.1 rfl
          cases as2 with
          | nil =>
            simp [mul_one] at hrest_eq
            exact ha2_ne hrest_eq
          | cons a3 as3 =>
            have hanc := ha.2.2.1 1 (by simp) (by simp)
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero] at hanc
            have hfold : (a2 :: a3 :: as3).foldr (· * ·) 1 = 1 := hrest_eq
            change a2.isAncestor ((a2 :: a3 :: as3).foldr (· * ·) 1) at hanc
            rw [hfold] at hanc
            have h0 : hlen a2 = 0 := by
              rcases hanc.1.1 with ⟨v, _, hl⟩
              have : hlen (1 : H3Coxeter) = 0 := by unfold hlen; rw [toFin_one]; decide
              omega
            rcases (h3_exact_length a2).1 with ⟨ws, hws_len, hws_eq⟩
            rw [h0] at hws_len
            have hws_nil : ws = [] := List.eq_nil_of_length_eq_zero hws_len
            subst hws_nil
            exact ha2_ne hws_eq.symm
        | cons b2 bs2 =>
          have hDA : isAncestorDecomp (a2 * as2.foldr (· * ·) 1) (a2 :: as2) := by
            refine ⟨by simp, rfl, ?_, ?_⟩
            · intro i hi hlt
              have h := ha.2.2.1 (i + 1) (by simp at hi ⊢; omega) (by simp at hlt ⊢; omega)
              simpa [List.drop_succ_cons] using h
            · intro hlt
              have h := ha.2.2.2 (by simp at hlt ⊢)
              simpa using h
          have hDB : isAncestorDecomp (a2 * as2.foldr (· * ·) 1) (b2 :: bs2) := by
            refine ⟨by simp, hrest_eq.symm, ?_, ?_⟩
            · intro i hi hlt
              have h := hb.2.2.1 (i + 1) (by simp at hi ⊢; omega) (by simp at hlt ⊢; omega)
              simpa [List.drop_succ_cons] using h
            · intro hlt
              have h := hb.2.2.2 (by simp at hlt ⊢)
              simpa using h
          exact congrArg (a :: ·) (ih _ _ hDA hDB)

/-! ### Explicit Ancestor Decomposition & Involution Length Function -/

/-- Recursive ancestor decomposition on `Fin 120` fueled by `n` (since `lenN` strictly decreases). -/
def ancDecompN : Nat → Nat → List Nat
  | 0, _ => []
  | _, 0 => []
  | fuel + 1, w =>
    let a := ancN w
    a :: ancDecompN fuel (mulN (invN a) w)

def ilenN (w : Nat) : Nat := (ancDecompN 16 w).length

/-- The canonical ancestor decomposition list in `H3Coxeter`. -/
def ancDecomp (w : H3Coxeter) : List H3Coxeter :=
  (ancDecompN 16 (toFin w).val).map (fun i => mk (repG i))

/-- The **involution length** `ilen(w)` of `w ∈ W(H_3)`. -/
def ilen (w : H3Coxeter) : Nat := (ancDecomp w).length

private theorem ancDecompN_valid_chk :
    (List.range 120).all (fun w =>
      if w == 0 then true
      else
        let ds := ancDecompN 16 w
        !(ds.isEmpty) &&
        ds.all (fun a => decide (a < 120)) &&
        (ds.foldr mulN 0 == w) &&
        (List.range ds.length).all (fun i =>
          if i + 1 < ds.length then
            let suf := (ds.drop i).foldr mulN 0
            (suf != 0) && (ds.getD i 0 == ancN suf)
          else
            isInvB (ds.getD i 0))) = true := by
  decide

private theorem foldr_mul_repG (ds : List Nat) (hds : ∀ a ∈ ds, a < 120) :
    (toFin ((ds.map (fun i => mk (repG i))).foldr (· * ·) 1)).val = ds.foldr mulN 0 := by
  induction ds with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [toFin_mul, ih (fun x hx => hds x (List.mem_cons_of_mem _ hx))]
    have ha : (toFin (mk (repG a))).val = a :=
      congrArg Fin.val (toFin_fromFin ⟨a, hds a (List.mem_cons_self ..)⟩)
    rw [ha]

theorem ancDecomp_isAncestorDecomp (w : H3Coxeter) (hw : w ≠ 1) :
    isAncestorDecomp w (ancDecomp w) := by
  have hw0 : (toFin w).val ≠ 0 := fun h => hw ((toFin_eq_iff w 1).mpr h)
  have hc := checkRange _ ancDecompN_valid_chk (toFin w).val (toFin w).isLt
  simp [hw0, Bool.and_eq_true] at hc
  have hne : ancDecomp w ≠ [] := by
    unfold ancDecomp
    intro h
    have := List.map_eq_nil_iff.mp h
    simp [this] at hc
  have hlt : ∀ a ∈ ancDecompN 16 (toFin w).val, a < 120 := hc.1.1.2
  have hprod : (ancDecomp w).foldr (· * ·) 1 = w := by
    rw [toFin_eq_iff, ancDecomp, foldr_mul_repG _ hlt]
    exact hc.1.2
  refine ⟨hne, hprod, ?_, ?_⟩
  · intro i hi hlt_i
    have hi' : i < (ancDecompN 16 (toFin w).val).length := by
      unfold ancDecomp at hlt_i; simpa using hlt_i
    have hstep := hc.2 i hi'
    have hi_succ : i + 1 < (ancDecompN 16 (toFin w).val).length := by
      unfold ancDecomp at hi; simpa using hi
    simp only [hi_succ, ↓reduceIte] at hstep
    have hdrop : ((ancDecomp w).drop i).foldr (· * ·) 1 ≠ 1 := by
      rw [ancDecomp, ← List.map_drop]
      intro h1
      have hv := congrArg (fun z => (toFin z).val) h1
      rw [foldr_mul_repG _ (fun a ha => hlt a (List.mem_of_mem_drop ha)), toFin_one] at hv
      exact hstep.1 hv
    have hanc := isAncestor_anc (((ancDecomp w).drop i).foldr (· * ·) 1) hdrop
    have heq_suf : (toFin (((ancDecomp w).drop i).foldr (· * ·) 1)).val =
                   ((ancDecompN 16 (toFin w).val).drop i).foldr mulN 0 := by
      rw [ancDecomp, ← List.map_drop]
      exact foldr_mul_repG _ (fun a ha => hlt a (List.mem_of_mem_drop ha))
    have hget : (ancDecomp w)[i]'hlt_i =
                fromFin ⟨ancN (toFin (((ancDecomp w).drop i).foldr (· * ·) 1)).val, by
                  have h := checkRange _ anc_chk _ (toFin (((ancDecomp w).drop i).foldr (· * ·) 1)).isLt
                  have hne' : (toFin (((ancDecomp w).drop i).foldr (· * ·) 1)).val ≠ 0 :=
                    fun z => hdrop ((toFin_eq_iff _ 1).mpr (by rw [toFin_one]; exact z))
                  simp [hne', Bool.and_eq_true] at h
                  exact h.1.1⟩ := by
      apply toFin_bijective.1; apply Fin.ext
      have h1 : (ancDecompN 16 (toFin w).val)[i]?.getD 0 =
                (ancDecompN 16 (toFin w).val)[i]'hi' := by
        simp [hi']
      rw [toFin_fromFin]
      change (toFin ((ancDecomp w)[i]'hlt_i)).val =
             ancN (toFin (((ancDecomp w).drop i).foldr (· * ·) 1)).val
      rw [heq_suf, ← hstep.2, h1]
      have hget_map : (ancDecomp w)[i]'hlt_i = mk (repG ((ancDecompN 16 (toFin w).val)[i]'hi')) := by
        unfold ancDecomp
        exact List.getElem_map (f := fun j => mk (repG j)) ..
      rw [hget_map]
      exact congrArg Fin.val (toFin_fromFin ⟨(ancDecompN 16 (toFin w).val)[i]'hi',
        hlt _ (List.getElem_mem hi')⟩)
    rw [hget]
    exact hanc
  · intro hlt_last
    have hlen_pos : 0 < (ancDecompN 16 (toFin w).val).length := by
      unfold ancDecomp at hlt_last
      rw [List.length_map] at hlt_last
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) hlt_last
    have hi' : (ancDecompN 16 (toFin w).val).length - 1 < (ancDecompN 16 (toFin w).val).length := by omega
    have hstep := hc.2 ((ancDecompN 16 (toFin w).val).length - 1) hi'
    have hnot : ¬ ((ancDecompN 16 (toFin w).val).length - 1 + 1 < (ancDecompN 16 (toFin w).val).length) := by omega
    simp only [hnot, ↓reduceIte] at hstep
    rw [isInvolution_iff]
    have h1 : (ancDecompN 16 (toFin w).val)[(ancDecompN 16 (toFin w).val).length - 1]?.getD 0 =
              (ancDecompN 16 (toFin w).val)[(ancDecompN 16 (toFin w).val).length - 1]'hi' := by
      simp [hi']
    rw [h1] at hstep
    have helem : (toFin ((ancDecomp w)[(ancDecomp w).length - 1]'hlt_last)).val =
                 (ancDecompN 16 (toFin w).val)[(ancDecompN 16 (toFin w).val).length - 1]'hi' := by
      unfold ancDecomp
      simp only [List.length_map, List.getElem_map]
      exact congrArg Fin.val (toFin_fromFin ⟨_, hlt _ (List.getElem_mem hi')⟩)
    rw [helem]
    exact hstep

theorem ilen_eq_ilenN (w : H3Coxeter) : ilen w = ilenN (toFin w).val := by
  unfold ilen ancDecomp ilenN
  exact List.length_map _

/-! ## Section 7: Main Disproof Theorems -/

/-- The explicit length-7 counterexample `w = s_2 s_1 s_3 s_2 s_3 s_2 s_1` (0-indexed `[1, 0, 2, 1, 2, 1, 0]`). -/
def wCE : H3Coxeter := mk [1, 0, 2, 1, 2, 1, 0]

/-- **Main Disproof of Hart & Rowley (2025) Conjecture 1.3 (`\\label{conj2}`)**:
In the finite Coxeter group `W(H_3)` of rank 3 (which satisfies Conjecture 1.2 by
`h3_has_ancestor_property`), the element `w = s_2 s_1 s_3 s_2 s_3 s_2 s_1` has:
- exact Coxeter length `ℓ(w) = 7`,
- unique ancestor decomposition `(s_2 s_1 s_3 s_2)(s_3)(s_2)(s_1)`,
- involution length **`ilen(w) = 4 > 3 = rank(H_3)`**. -/
theorem h3_conj_1_3_counterexample :
    (toFin wCE).val = 55 ∧
    hlen wCE = 7 ∧
    isAncestorDecomp wCE [mk [1, 0, 2, 1], mk [2], mk [1], mk [0]] ∧
    (∀ as, isAncestorDecomp wCE as → as = [mk [1, 0, 2, 1], mk [2], mk [1], mk [0]]) ∧
    ilen wCE = 4 ∧
    ilen wCE > 3 := by
  have h55 : (toFin wCE).val = 55 := by decide
  have hl7 : hlen wCE = 7 := by unfold hlen; rw [h55]; decide
  have hdecomp_eq : ancDecomp wCE = [mk [1, 0, 2, 1], mk [2], mk [1], mk [0]] := by
    unfold ancDecomp
    rw [h55]
    have hN : ancDecompN 16 55 = [20, 3, 2, 1] := by decide
    rw [hN]
    simp only [List.map_cons, List.map_nil]
    have hr0 : repG 20 = [1, 0, 2, 1] := by decide
    have hr1 : repG 3 = [2] := by decide
    have hr2 : repG 2 = [1] := by decide
    have hr3 : repG 1 = [0] := by decide
    rw [hr0, hr1, hr2, hr3]
  have hw_ne : wCE ≠ 1 := by
    intro h
    have := (toFin_eq_iff wCE 1).mp h
    rw [h55, toFin_one] at this
    omega
  have hAD : isAncestorDecomp wCE [mk [1, 0, 2, 1], mk [2], mk [1], mk [0]] := by
    rw [← hdecomp_eq]
    exact ancDecomp_isAncestorDecomp wCE hw_ne
  have huniq : ∀ as, isAncestorDecomp wCE as → as = [mk [1, 0, 2, 1], mk [2], mk [1], mk [0]] :=
    fun as has => h3_ancestor_decomp_unique wCE as _ has hAD
  have hilen : ilen wCE = 4 := by
    rw [ilen, hdecomp_eq]; rfl
  exact ⟨h55, hl7, hAD, huniq, hilen, by omega⟩

/-- Direct refutation of the universally quantified Conjecture 1.3 statement for `W(H_3)`. -/
theorem h3_conj_1_3_disproved :
    ¬ (∀ w : H3Coxeter, ilen w ≤ 3) := by
  intro hall
  have h := hall wCE
  have h4 := h3_conj_1_3_counterexample.2.2.2.2.1
  omega

/-- Complete classification: **exactly 3 elements** of `W(H_3)` (`55, 57, 68`) satisfy
`ilen(w) > 3`, and all three satisfy `ilen(w) = 4`. -/
private theorem all_ce_chk :
    (List.range 120).all (fun i =>
      (decide (ilenN i > 3)) == (i == 55 || i == 57 || i == 68)) = true ∧
    ilenN 55 = 4 ∧ ilenN 57 = 4 ∧ ilenN 68 = 4 ∧
    (List.range 120).filter (fun i => decide (ilenN i > 3)) = [55, 57, 68] := by
  decide

theorem h3_conj_1_3_all_counterexamples :
    (∀ w : H3Coxeter, ilen w > 3 ↔ (toFin w).val = 55 ∨ (toFin w).val = 57 ∨ (toFin w).val = 68) ∧
    (∀ w : H3Coxeter, ilen w > 3 → ilen w = 4) ∧
    (List.range 120).filter (fun i => decide (ilenN i > 3)) = [55, 57, 68] := by
  refine ⟨?_, ?_, all_ce_chk.2.2.2.2⟩
  · intro w
    rw [ilen_eq_ilenN]
    have h := checkRange _ all_ce_chk.1 (toFin w).val (toFin w).isLt
    have hb := eq_of_beq h
    constructor
    · intro hgt
      have h1 : (decide (ilenN (toFin w).val > 3)) = true := decide_eq_true hgt
      rw [hb] at h1
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · intro hor
      have h1 : ((toFin w).val == 55 || (toFin w).val == 57 || (toFin w).val == 68) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq]
        rcases hor with h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
      rw [← hb] at h1
      exact of_decide_eq_true h1
  · intro w hgt
    rw [ilen_eq_ilenN] at hgt ⊢
    have h := checkRange _ all_ce_chk.1 (toFin w).val (toFin w).isLt
    have hb := eq_of_beq h
    have h1 : (decide (ilenN (toFin w).val > 3)) = true := decide_eq_true hgt
    rw [hb] at h1
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (h1 | h2) | h3
    · rw [h1]; exact all_ce_chk.2.1
    · rw [h2]; exact all_ce_chk.2.2.1
    · rw [h3]; exact all_ce_chk.2.2.2.1

/-- **Disproof of Hart & Rowley's Section 3 suspicion**:
Since the involution suffixes of `w` are the involution prefixes of `w⁻¹`, the suffix
involution length of `w` is `ilen(w⁻¹)`. For `w = s_2 s_1 s_3 s_2 s_3 s_2 s_1`,
`ilen(w) = 4` while `ilen(w⁻¹) = 3`. -/
theorem h3_suffix_ilen_mismatch :
    ilen wCE = 4 ∧ ilen (inv wCE) = 3 ∧ ilen wCE ≠ ilen (inv wCE) := by
  have h4 := h3_conj_1_3_counterexample.2.2.2.2.1
  have h3 : ilen (inv wCE) = 3 := by
    rw [ilen_eq_ilenN, toFin_inv, h3_conj_1_3_counterexample.1]
    decide
  exact ⟨h4, h3, by omega⟩

end H3Coxeter
end HartRowleyH3

/-! ## Axiom Audit -/
#print axioms HartRowleyH3.h3_coxeter_relations
#print axioms HartRowleyH3.H3Coxeter.h3_power_relations
#print axioms HartRowleyH3.H3Coxeter.h3_presentation_equiv
#print axioms HartRowleyH3.H3Coxeter.h3_exact_length
#print axioms HartRowleyH3.H3Coxeter.h3_has_ancestor_property
#print axioms HartRowleyH3.H3Coxeter.h3_ancestor_decomp_unique
#print axioms HartRowleyH3.H3Coxeter.h3_conj_1_3_counterexample
#print axioms HartRowleyH3.H3Coxeter.h3_conj_1_3_disproved
#print axioms HartRowleyH3.H3Coxeter.h3_conj_1_3_all_counterexamples
#print axioms HartRowleyH3.H3Coxeter.h3_suffix_ilen_mismatch
