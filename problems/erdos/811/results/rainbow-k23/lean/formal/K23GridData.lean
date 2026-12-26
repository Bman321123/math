import K23ScalarBridge

/-! Forty equal intervals cover all normalized agreements. We round
agreement up for prices and activity, and down for reward. -/
namespace K23.Grid
open GeneralCycles TripleBlocks

def index (t k : Nat) := 40*k/t

def fee (i : Nat) : Int :=
  if i < 30 then min 145000 (min (152500-3125*((i:Int)+1)) (240000-7500*((i:Int)+1)))
  else 0

def score (i : Nat) : Int :=
  ([184872,171069,159235,148744,138347,130833,167775,166097,164138,161897,
    184875,180572,175988,171122,173475,167297,165338,157847,151763,142772,
    138250,133822,129488,125247,121100,117047,113088,109222,105450,101772,
    105688,94697,83800,72997,62288,51672,41150,30722,20388,10147] : List Int)[i]?.getD 0

def price (t k : Nat) := fee (index t k) * sq t
def res (t k : Nat) := score (index t k) * sq t

def levels (t : Nat) : Layers :=
  [(6*t/40,20452),(10*t/40,15750),(14*t/40,6924),(16*t/40,6400),(18*t/40,25038)]

def gain (i : Nat) : Int :=
  let d := 40-(i:Int)
  404000*40*d+75000*(d*d)

def rate (i s r h : Nat) : Nat :=
  if h < i+1 then 0 else
  let w := min 1600 (30*(80-2*(i+1)-h))
  if 40 ≤ i+1+h+s then (if 40 ≤ i+1+h+r then 0 else w)
  else if 40 ≤ i+1+h+r then w else 3200

def credit (i s r : Nat) : Int :=
  20452*(rate i s r 6 : Int)+15750*(rate i s r 10 : Int)+6924*(rate i s r 14 : Int)+
  6400*(rate i s r 16 : Int)+25038*(rate i s r 18 : Int)

theorem bounds : ∀ i : Fin 40, 0 ≤ fee i ∧ fee i ≤ 145000 ∧ score i ≤ 184876 ∧
    (20 ≤ i.val → gain i ≤ 1600*(fee i + score i)) := by native_decide

theorem triples : ∀ a b c : Fin 40, 77 ≤ a.val+b.val+c.val →
    score a+score b+score c ≤ 2*184876 := by native_decide

theorem table : ∀ i : Fin 20, ∀ s r : Fin 41,
    gain i ≤ 1600*(fee i + score i)+credit i s r+150000*(sq s+sq r) := by native_decide

theorem bucket {t : Nat} (ht : 0 < t) (k : Nat) :
    index t k*t ≤ 40*k ∧ 40*k < (index t k+1)*t :=
  ⟨Nat.div_mul_le_self _ _,by
    unfold index
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm _ t]
    have := Nat.mod_add_div (40*k) t
    have := Nat.mod_lt (40*k) ht
    omega⟩

theorem idx {t k : Nat} (h : k < t) : index t k < 40 := by
  unfold index
  exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)

theorem idx_le {t k : Nat} (ht : 0 < t) (h : k ≤ t) : index t k ≤ 40 := by
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans (bucket ht k).1 (by omega)) ht

end K23.Grid
