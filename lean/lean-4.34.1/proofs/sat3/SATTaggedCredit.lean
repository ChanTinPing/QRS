module

public import SATTaggedNormal
public import SATSelectedHighCuts
@[expose] public section

/-! A common channel price for all boxes; the local caps on r_j may be
substituted after taking the tangent, not inside its base point. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Finset
open Response.SAT
open Response.SATModel.Boundary (rate rate_pos regular stationary)
local notation "refPrior" => Response.SATModel.Boundary.prior

def rowP (Γ : ChannelLaw) := taggedP rate (pushPair avoid_cont Γ Γ)

def unitCost (Γ : ChannelLaw) (j : Nat) :=
  taggedAmount rate Γ j - 0.0302 * highBlueR rate Γ j 0 * highBlueR rate Γ j 2

def rowQ (Γ : ChannelLaw) (j : Nat) :=
  (1-rowP Γ j)*unitCost Γ j

theorem row_zero (Γ : ChannelLaw) : rowP Γ 0 = 1 := by
  simp [rowP,taggedP,left]

theorem row_nonneg (Γ : ChannelLaw) (j : ℕ) : 0 ≤ rowP Γ j :=
  tag_nonneg rate_pos.le _ _

theorem row_le (Γ : ChannelLaw) (j : ℕ) : rowP Γ j ≤ 1 :=
  tag_le _ _ _

theorem unit_nonneg {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (hm : 0.393 ≤ mixed Γ 2 0) {j : ℕ} (hj : 0 < j) :
    0 ≤ unitCost Γ j := by
  have hr := (blue_anti Γ hj (Nat.le_refl 0)).trans (rate₁ hc hm)
  have h : 0.0302 * highBlueR rate Γ j 0 ≤ (coeff 1:ℝ)/1000000000000 := by
    exact (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 0.0302)).trans
      (by norm_num [coeff,List.getD])
  apply sub_nonneg.mpr
  apply le_trans (mul_le_mul h (blue_anti Γ (Nat.le_refl j) (by decide : 1 ≤ 2))
      (highBlueR_nonneg rate_pos.le Γ j 2) (by positivity))
  exact single_le_sum (f:=fun t => (coeff (t+1):ℝ)/1000000000000 * highBlueR rate Γ j (t+1))
    (fun i _ => mul_nonneg (by positivity) (highBlueR_nonneg rate_pos.le Γ _ _))
    (show 0 ∈ range 25 by decide)

theorem rowQ_nonneg {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (hm : 0.393 ≤ mixed Γ 2 0) (j : ℕ) : 0 ≤ rowQ Γ j := by
  rcases j with _|j
  · simp [rowQ,row_zero]
  exact mul_nonneg (sub_nonneg.mpr (row_le Γ _)) (unit_nonneg hc hm (Nat.succ_pos _))

theorem rowQ_le {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) (j : ℕ) :
    let M := pushPair avoid_cont Γ Γ
    rowQ Γ j ≤ ∑' t, resid rate M j t * raw rate M 0 t := by
  rcases j with _|j
  · simp [rowQ,rowP,resid,taggedP,left]
  refine le_trans ?_ (actual_price Γ hc (Nat.succ_pos j))
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (sub_nonneg.mpr (row_le Γ _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [(normal_mem hc).2]) (highBlueR_nonneg rate_pos.le Γ _ _))
    (highBlueR_nonneg rate_pos.le Γ _ _)

theorem row_estimate {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (hf : Γ = transform rate Γ) (hm : 0.393 ≤ mixed Γ 2 0) (J : ℕ) :
    estimate (1-2*priorMean) 0.047 (rowP Γ) (rowQ Γ) J ≤ priorMean-mixed Γ 2 0 :=
  stationary_estimate regular hc rate_pos.le stationary (selected_weighted_star_second hc hf)
    J (rowQ Γ) (rowQ_nonneg hc hm) (by norm_num : (0:ℝ) < 0.047)
    (squared_budget hc) (rowQ_le hc)

#print axioms row_estimate
end Response.SATSign.Tagged