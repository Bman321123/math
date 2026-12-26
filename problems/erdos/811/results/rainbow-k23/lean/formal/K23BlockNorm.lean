import K23ScalarRate
import K23GeneralSymmetry

namespace K23.TripleBlocks
open GeneralCycles BinarySplits
variable {t : Nat}

def sqdiff (a b : Nat) : Int := ((a:Int)-b)*(a-b : Int)

private theorem same (a : Nat) : sqdiff a a = 0 := by simp [sqdiff]
private theorem rev (a b : Nat) : sqdiff a b = sqdiff b a := by
  unfold sqdiff
  rw [← Int.neg_sub (a:Int) (b:Int),Int.neg_mul_neg]

def sq (x : Nat) : Int := (x:Int)*x

private theorem three {u : Quad t} (hu : u.valid) :
    sqdiff (u.block 0 1) (u.block 1 0) = sq u.mag ∧
    sqdiff (u.block 1 2) (u.block 2 1) = sq u.mag ∧
    sqdiff (u.block 2 0) (u.block 0 2) = sq u.mag := by
  have eq (a b : Nat) (e : (a:Int)-b = (u.b:Int)-u.c) : sqdiff a b = sq u.mag := by
    unfold sqdiff sq
    rw [e]
    rcases Nat.le_total u.b u.c with h|h
    · rw [show (u.b:Int)-u.c = -(u.mag:Int) by unfold Quad.mag DegreeSix.skew; omega,Int.neg_mul_neg]
    · rw [show (u.b:Int)-u.c = (u.mag:Int) by unfold Quad.mag DegreeSix.skew; omega]
  unfold Quad.valid at hu
  refine ⟨eq _ _ rfl,eq _ _ ?_,eq _ _ ?_⟩ <;> simp only [Quad.block] <;> omega

private theorem six (g : Colour → Int) :
    Trace.total Trace.palette g = g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + 0))))) := rfl

private theorem block_sq {u : Quad t} (hu : u.valid) :
    let M := u.block
    sqdiff (M 0 1) (M 1 0) + sqdiff (M 0 2) (M 2 0) +
      sqdiff (M 1 0) (M 0 1) + sqdiff (M 1 2) (M 2 1) +
      sqdiff (M 2 0) (M 0 2) + sqdiff (M 2 1) (M 1 2) = 6*sq u.mag := by
  obtain ⟨a,b,c⟩ := three hu
  dsimp only
  rw [rev (u.block 0 2),rev (u.block 1 0),rev (u.block 2 1),a,b,c]
  omega

set_option maxHeartbeats 800000 in
theorem anti_norm {u v : Quad t} (hu : u.valid) (hv : v.valid) :
    Trace.norm (Trace.anti (fun i j => ↑(blockPair u v i j))) = 6*(sq u.mag+sq v.mag) := by
  change Trace.pairs Trace.palette (fun i j => sqdiff (blockPair u v i j) (blockPair u v j i)) = _
  simp only [Trace.pairs,six,same]
  have a := block_sq hu
  have b := block_sq hv
  dsimp only at a b
  simp only [blockPair,Fin.val_zero,Fin.val_one,show (2:Colour).val = 2 by rfl,
    show (3:Colour).val = 3 by rfl,
    show (4:Colour).val = 4 by rfl,
    show (5:Colour).val = 5 by rfl, Nat.reduceMod,Nat.reduceLT,
    Nat.reduceSub,if_true,if_false,same]
  omega

end K23.TripleBlocks
