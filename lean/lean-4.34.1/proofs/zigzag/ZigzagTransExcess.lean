module

public import ZigzagTransResidual
@[expose] public section
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard
variable {c : ℕ} {U : Finset (Block n)} {t : EdgeField n}
  {Z : Finset (Label n (c+1))} {r : ℝ}

theorem upper_cost (hl : c+1 ≤ n) (h : Pack U (E \ Zigzag.holes Z) c) (hr : 0 ≤ r)
    (sub : E ⊆ ER.pairs n) (t : EdgeField n) (k : ℕ) :
    let F := E \ Zigzag.holes Z
    excess Z U E t r (extension n c k) ≤ fieldError Z E t + 2*principal Z F r +
      2*((F.card:ℝ) * Uniform.intensity n (c+1)-Hazard.budget Z F) +
      2*activatedDirt Z F + starResidual Z U F r k := by
  intro F
  have pl := h.large
  have hb := budget_le (F := F) (show 2 ≤ c+1 by omega) hl (sdiff_subset.trans sub) Z
  have hx := mul_le_mul_of_nonneg_left hb (show 0 ≤ ((c+1).choose 2:ℝ)*r by positivity)
  have hh := star_residual (Z := Z) h hr k
  have hu : 0 ≤ fair (c+1)*(F.card*Uniform.intensity n (c+1)) :=
    mul_nonneg (fair_pos _).le (by unfold Uniform.intensity expected; positivity)
  have hc := rowCost_nn Z F
  unfold excess upperExponent anchor principal
  dsimp only
  unfold noForcePay savingFloor
  unfold F at *
  linarith only [hx,hh,hu,hc]
#print axioms upper_cost

end Response.Zigzag.Replica.FibreRepair.Transition
end
