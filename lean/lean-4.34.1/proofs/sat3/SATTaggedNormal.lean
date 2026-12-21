module

public import SATTaggedBound
public import SATSelectedHighEnvelope
public import Response.SATSign.FaceHighTaylor
@[expose] public section

/-! Exact mass of the untagged reference and the squared-mass budget. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Finset
open Response.SAT
open Response.ER (UnitInterval)
open Response.SATModel.Boundary (rate rate_pos in_box)
local notation "refPrior" => Response.SATModel.Boundary.prior

def priorMean := ∫ u : UnitInterval, u.val ∂(refPrior).toMeasure

theorem mean_bounds : 0.4291990799 ≤ priorMean ∧ priorMean ≤ 0.4291995953 := by
  have h : ((4291990799:ℕ):ℝ) ≤ 10^10*Shape.prior refPrior 1 ∧
      10^10*Shape.prior refPrior 1 ≤ ((4291995953:ℕ):ℝ) :=
    Response.SATModel.Field.Mesh.anchors in_box 0
  simp only [Shape.prior,pow_one] at h
  unfold priorMean
  norm_num at h
  constructor <;> linarith only [h.1,h.2]

theorem normal_eq {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) :
    normal rate (pushPair avoid_cont Γ Γ) = Real.exp (-(rate*priorMean^2)) := by
  have h : highWMoment (pushPair avoid_cont Γ Γ) 0 = highBlueR 1 Γ 0 0 := by
    simp only [highWMoment,highBlueR,pow_zero,mul_one,one_mul]
  have h₀ : mixed Γ 0 0 = 1 := by simp [mixed,mono]
  have h₁ : mixed Γ 1 0 = priorMean := by rw [Shape.mean hc];simp [Shape.prior,priorMean]
  rw [normal,h,highBlueR_mixed,h₀,h₁]
  congr 1
  ring

set_option maxHeartbeats 1300000 in
theorem normal_mem {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) :
    0.30758 ≤ normal rate (pushPair avoid_cont Γ Γ) ∧
    normal rate (pushPair avoid_cont Γ Γ) ≤ 0.3077 := by
  have hm : 0 ≤ priorMean := le_trans (by norm_num) mean_bounds.1
  have hl := mul_le_mul selected_warning_rate_bounds.1
    (pow_le_pow_left₀ (by norm_num) mean_bounds.1 2) (sq_nonneg _) rate_pos.le
  have hu := mul_le_mul selected_warning_rate_bounds.2
    (pow_le_pow_left₀ hm mean_bounds.2 2) (sq_nonneg _) (by norm_num)
  have hlo := (priceExp_bounds (x := -0.5895) (n:=9) (by norm_num) (by decide)).1
  have hhi := (priceExp_bounds (x := -0.5894) (n:=9) (by norm_num) (by decide)).2
  norm_num [priceExpCenter,priceExpError,sum_range_succ,Nat.factorial] at hlo hhi
  have h₁ : 0.55460 ≤ Real.exp (-(rate*priorMean^2)/2) :=
    le_trans (by linarith only [hlo] : (0.55460:ℝ) ≤ Real.exp (-0.5895))
      (Real.exp_le_exp.mpr (by linarith only [hu]))
  have h₂ : Real.exp (-(rate*priorMean^2)/2) ≤ 0.5547 :=
    le_trans (Real.exp_le_exp.mpr (by linarith only [hl] :
      -(rate*priorMean^2)/2 ≤ -0.5894)) (by linarith only [hhi])
  rw [normal_eq hc,show -(rate*priorMean^2) = -(rate*priorMean^2)/2 + -(rate*priorMean^2)/2 by ring,
    Real.exp_add,← sq]
  constructor
  · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h₁ 2)
  · exact (pow_le_pow_left₀ (Real.exp_pos _).le h₂ 2).trans (by norm_num)

theorem squared_budget {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) :
    1-2*priorMean-normal rate (pushPair avoid_cont Γ Γ)^2 ≤ 0.047 := by
  linarith only [mean_bounds.1,pow_le_pow_left₀ (by norm_num) (normal_mem hc).1 2]

#print axioms squared_budget
end Response.SATSign.Tagged