module

public import ZigzagHighGraphPairWindow
public import ZigzagMarkedMoments
@[expose] public section

/-! The actual high-side fixed-mark graph weight is a marked proper
term. Its pair moment has exactly the joint exponent used above. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

def highMarkedTerm {x b : ℕ} (k : ℕ) (P : Finset (Block x)) (T : ℝ)
    (a : Fin x → Bool × Bool) (s : Bool) : MarkedTerm x (Label x b) :=
  let β := topTilt x k b
  let z := highLabelProb b β a s
  let θ := highSideField T z
  ⟨internal P,θ,highLabelPenalty b β a s,fairIntensity z-(∑ e ∈ ER.pairs x, θ e)/2⟩

set_option maxHeartbeats 800000 in
theorem highMarkedTerm_pair_mean {x b k : ℕ} (P Q : Finset (Block x)) (T : ℝ) (a : Fin x → Bool × Bool) :
    finiteMean (fun G =>
      (highMarkedTerm (b:=b) k P T a true).weight (fun U => inside U.val) G *
      (highMarkedTerm (b:=b) k Q T a false).weight (fun U => inside U.val) G) =
        highPairGraphMass (k:=k) (b:=b) P Q T a := by
  simp_rw [MarkedTerm.weight_mul]
  unfold highMarkedTerm MarkedTerm.pair MarkedTerm.weight highPairGraphMass taggedGraphMass finiteMean
  dsimp only
  rw [← mul_sum,sum_add_distrib]
  simp only [sub_eq_add_neg,neg_add,add_div]
  rw [← mul_div_assoc,← mul_assoc,← exp_add]
  congr 2
  ring

end Response.Zigzag.Replica.FibreRepair
