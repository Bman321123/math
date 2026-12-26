import K23GeneralClose
import K23TripleBlocks
import K23OrderedTriples

namespace K23.GeneralCycles
open TripleBlocks
variable {t : Nat}

def maxDiag (M : Table) :=
  max (max (M 0 0) (M 1 1)) (max (max (M 2 2) (M 3 3)) (max (M 4 4) (M 5 5)))

def valueUpper (t : Nat) (lam : Int) (M : Table) : Int :=
  let A : Trace.Matrix := fun i j => ↑(M i j)
  125000*((t:Int)*t) + 100000*(Trace.gain A - 2*(Trace.tr A - maxDiag M)) +
    (625000*t+lam*t-200000)*((t:Int)-Trace.tr A)

structure Config where
  lam : Int
  prices : List Int
  scores : List Int
  layers : Layers

def Config.price (c : Config) (k : Nat) := c.prices[k]?.getD 0
def Config.res (c : Config) (k : Nat) := c.scores[k]?.getD 0

def inspect (t : Nat) (c : Config) (M : Table) (k : Nat) (w : Nat → Nat) :=
  (c.layers.all fun p => legal t M k p.1 (w p.1)) &&
    decide (valueUpper t c.lam M ≤ c.price k + c.res k + pay w c.layers)

-- Cache the candidate once per layer. Both orientations still have to
-- pass the separate legality and payment checks in inspect.
@[noinline] def cachedRates (t : Nat) (M : Table) (k : Nat) : List Nat :=
  (List.range (t/2)).map (rate t M k)

def readRate (ws : List Nat) (j : Nat) : Nat := ws[j]?.getD 0

def testPair (t : Nat) (c : Config) (M : Table) :=
  let k := sumSix (fun i => M i i)
  if 0 < k ∧ 2*k < t then
    let w := readRate (cachedRates t M k)
    inspect t c M k w && inspect t c (fun i j => M j i) k w
  else true

def canonical (u : Quad t) := decide (u.block 0 0 ≤ u.block 1 1 ∧
  u.block 1 1 ≤ u.block 2 2 ∧ (u.block 1 1 = u.block 2 2 → u.block 0 1 ≤ u.block 0 2))

def lowQuads (t : Nat) := (quads t).filter (fun u => 2*u.trace < t && canonical u)
@[noinline] def checkQuads (c : Config) (qs : List (Quad t)) :=
  qs.all fun u => qs.all fun v =>
    if 2*(u.trace+v.trace) < t then testPair t c (blockPair u v) else true

def checkTable (t : Nat) (c : Config) := checkQuads c (lowQuads t)

theorem block_trace (u v : Quad t) :
    sumSix (fun i => blockPair u v i i) = u.trace + v.trace := by
  change u.a + (u.d + ((u.a + u.b + u.c + u.d - t) +
    (v.a + (v.d + ((v.a + v.b + v.c + v.d - t) + 0))))) = _
  unfold Quad.trace
  omega

def sixteen : Config := ⟨29000,
  [0,37040000,35040000,33040000,31040000,29040000,27040000,25040000,23040000,
   18240000,13440000,8640000,3840000],
  [0,37003040,37004480,29796480,36702400,36520000,37000000,34836000,31872000,
   29283000,26844000,24555000,22416000,19467000,12828000,6339000],
  [(1,11370),(3,24660),(4,12550),(5,12000),(6,9000),(7,3000)]⟩

def eighteen : Config := ⟨29000,
  [0,46980000,44910000,42660000,40410000,38160000,35910000,33660000,31410000,
   29160000,23760000,18360000,12960000,7560000],
  [0,47652560,41078720,35409280,47656720,45762480,47654000,46875600,45210000,
   40563000,37616000,34819000,32172000,29675000,29488000,21891000,14444000,7147000],
  [(2,4110),(3,28640),(4,9010),(5,12350),(6,10710),(7,9130)]⟩

end K23.GeneralCycles
