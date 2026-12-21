module

public import ZigzagProfileDiagonal
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Residue FibreRepair
variable {n x k b f : ℕ} {P : Finset (Block n)} {V : Block n}
variable {θ β H ε : ℝ}

def screen (P : Finset (Block n)) (V : Block n) (b : ℕ) (θ β H : ℝ) (X : Graph n) :=
  patchDensity P V b θ β X ≤ exp H * 2^(internal P).card

theorem screen_first
    (h : OnResidue P V x b k f) (hx : 2 ≤ x) (hk : 0 < k) (hb : b ≤ x)
    (hβ : β = topTilt x k b)
    (hr : doubleMass P P V V b θ β ≤ singleMass P V b θ β * singleMass P V b θ β *
      exp (leadingInteraction P P V V b β (f/(ER.pairs x).card) + 1))
    (hc : exp (4*(b:ℝ)^2 + topPoissonMean x k b + 1 - H) ≤ ε) :
    1-ε ≤ finiteMean (clipped P V b θ β (screen P V b θ β H)) := by
  subst β
  let t := topTilt x k b
  let A := H + (f:ℝ)*log 2
  have hm : 0 < singleMass P V b θ t := graphMass_pos _ _ _
  have hs := cutoffMean_loss (patchDensity P V b θ t) (patchDensity_nonneg P V b θ t) A
  have hz : exp A = exp H * 2^(internal P).card := by
    unfold A
    rw [h.edges,exp_add,exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)]
  rw [patchDensity_mean,hz] at hs
  have hh : finiteMean (fun X => (patchDensity P V b θ t X)^2) ≤
      exp (leadingInteraction P P V V b t (f/(ER.pairs x).card) + 1) := by
    simp only [sq,patchDensity_joint]
    rw [div_le_iff₀ (mul_pos hm hm),mul_comm (exp _)]
    exact hr
  have he := hs.trans (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
  rw [← exp_add] at he
  have hw : -(H+(f:ℝ)*log 2) + (leadingInteraction P P V V b t (f/(ER.pairs x).card) + 1) ≤
      4*(b:ℝ)^2 + topPoissonMean x k b + 1 - H := by
    unfold t
    linarith only [diagonal h hx hk hb]
  have hl := he.trans ((exp_le_exp.mpr hw).trans hc)
  exact sub_le_comm.mp hl

#print axioms screen_first
end Response.Zigzag.Replica.Profile
