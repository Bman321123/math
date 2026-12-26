import K23BlockNorm
import K23FinitePaid
import K23UniformEndpoints
import K23LowWeights

namespace K23.GeneralCycles
open TripleBlocks Wedge
open BinarySplits (V Colouring)
variable {t : Nat} {f : Colouring t} {x y : V t}
variable {lam : Int} {price res : Nat → Int} {ls : Layers}

def Scalar (t : Nat) (lam : Int) (price res : Nat → Int) (ls : Layers) : Prop :=
  ∀ k s r, 0 < k → 2*k < t → s ≤ t → r ≤ t →
    reward t lam k ≤ price k + res k + pay (layer t k s r) ls + 150000*(sq s + sq r)

private theorem paid_block (hf : Balanced (6*t+1) t f) (avoid : ¬Rainbow f)
    (lev : ∀ a ∈ ls, 2*a.1 < t) (sc : Scalar t lam price res ls)
    (xy : x ≠ y) (low : 2*count f x y < t)
    {p : Colour → Colour} {s : Triangle.Mask} (hs : s ∈ Triangle.sides) (tw : Cut.Twins f s x y)
    (ii : inj p) (sur : onto p) (send : sends p s 7)
    {u v : Quad t} (hu : u.valid) (hv : v.valid)
    (e : comparison (recolour f p) x y = blockPair u v) :
    Paid lam price res ls f x y (layer t (count f x y) u.mag v.mag) := by
  let g := recolour f p
  have hg := balanced f p hf ii sur
  have ag := avoids f p avoid ii
  have eq : sumSix (fun i => comparison g x y i i) = count f x y := counts f p ii x y
  rw [e,block_trace] at eq
  refine ⟨?_,fun _ => ?_⟩
  · intro a ha
    apply restore xy hs tw ii sur send
    rw [e,←eq]
    exact legal_layer (flow hu hv) (lev a ha)
  rw [costs,if_neg (by omega),Int.add_zero,← energy_recolour lam f p ii sur]
  change energy lam g x y ≤ _
  let M := Trace.comparison g x y
  have tr : Trace.tr M = (count f x y : Int) := by
    rw [Trace.trace_agreement]
    exact congrArg (fun z : Nat => (z:Int)) (counts f p ii x y)
  have m : M = fun i j => ↑(blockPair u v i j) := by
    rw [←e]
    exact funext fun i => funext fun j => DegreeSix.sameEntries g x y i j
  have sk : 25000*Trace.norm (Trace.anti M) ≤ Trace.variation M t :=
    Trace.comparison_skew g hg ag xy
  have an : Trace.norm (Trace.anti M) = 6*(sq u.mag+sq v.mag) := by
    rw [m,anti_norm hu hv]
  have id := Trace.energy_cost (t := t) g x y lam
  have diag := (Trace.comparison_diag_le g hg xy).2
  change M (g x y) (g x y) ≤ Trace.tr M at diag
  change energy lam g x y + Trace.cost M t lam (g x y) =
    (if Trace.tr M < (t:Int) then Trace.linearGain t lam (Trace.tr M) else 0) at id
  unfold Trace.cost at id
  rw [tr,if_pos (by omega),if_pos (by omega)] at id
  have b := sc _ _ _ (positive f x y) low (Quad.sizes hu) (Quad.sizes hv)
  rw [reward,if_pos (by omega)] at b
  omega

theorem scalar_both (hf : Balanced (6*t+1) t f) (avoid : ¬Rainbow f)
    (lev : ∀ a ∈ ls, 2*a.1 < t) (sc : Scalar t lam price res ls)
    (ab : ∀ k, 0 < k → t ≤ 2*k → reward t lam k ≤ price k + res k)
    (x y : V t) :
    ∃ w, Paid lam price res ls f x y w ∧ Paid lam price res ls f y x w := by
  by_cases h : x ≠ y ∧ 2*count f x y < t
  · obtain ⟨xy,low⟩ := h
    obtain ⟨s,hs,tw⟩ := Triangle.oriented f hf avoid xy (show count f x y < t by omega)
    obtain ⟨p,ii,sur,send⟩ := normalize_one hs
    have hg := balanced f p hf ii sur
    obtain ⟨u,hu,v,hv,e⟩ := blocks_cover hg xy (twins f p tw send)
    have a := of_decide_eq_true (List.mem_filter.mp hu).2
    have b := of_decide_eq_true (List.mem_filter.mp hv).2
    refine ⟨_,paid_block hf avoid lev sc xy low hs tw ii sur send a b e,?_⟩
    have rev : Cut.Twins f s y x := fun z yz xz => (tw z xz yz).symm
    have swap : comparison (recolour f p) y x = blockPair u.flip v.flip := by
      rw [flip_pair,←e]
      exact funext fun i => funext fun j => (comparison_swap _ x y hg j i).symm
    have h := paid_block hf avoid lev sc xy.symm (by rw [count_sym hf y x]; exact low)
      hs rev ii sur send (Quad.flip_valid a) (Quad.flip_valid b) swap
    simpa only [count_sym hf y x,Quad.flip_mag] using h
  have other (u v : V t) (far : u ≠ v → t ≤ 2*count f u v) :
      Paid lam price res ls f u v (fun _ => 0) := by
    refine ⟨fun _ _ => ⟨by omega,by intro h; omega,by intro h; omega,by intro h; omega⟩,?_⟩
    intro uv
    have z (l : Layers) : pay (fun _ => 0) l = 0 := by
      induction l with
      | nil => rfl
      | cons p l ih => cases p; simp [pay,ih]
    rw [costs,if_pos ⟨uv,far uv⟩,z]
    have := ab _ (positive f u v) (far uv)
    omega
  have far (xy : x ≠ y) : t ≤ 2*count f x y := Nat.le_of_not_gt fun low => h ⟨xy,low⟩
  exact ⟨_,other x y far,other y x (fun yx => (count_sym hf x y) ▸ far (Ne.symm yx))⟩

end K23.GeneralCycles
