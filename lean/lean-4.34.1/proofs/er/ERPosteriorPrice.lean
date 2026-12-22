module

public import ERLikelihoodDiff
public import ERPosteriorSmooth
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
@[expose] public section

/-! Accounting for the hidden word before and after the independent
slot observations. -/
noncomputable section
namespace Response.ERLower.Information
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph ReportFixed
open scoped Classical Topology

variable {A : Type} [Fintype A] {Γ : Channel A} {h : ℕ}

local instance : IsProbabilityMeasure Γ.val := Γ.property

variable {X : Type} [Fintype X] (K : Reader Γ) (B : Packet A X h)

def weight (q : Fin h → Posterior A) (x : X) :=
  B.law.w x * K.likelihood (B.request x) q

theorem weight_nn (q : Fin h → Posterior A) (x : X) : 0 ≤ weight K B q x :=
  mul_nonneg (B.law.nonneg _) (prod_nonneg fun _ _ => K.nonneg _ _)

theorem weight_cont (x : X) : Continuous (fun q => weight K B q x) :=
  continuous_const.mul (K.continuous _)

theorem total_cont : Continuous (fun q => total (weight K B q)) :=
  continuous_finsetSum _ fun x _ => weight_cont _ _ x

theorem missing_cont : Continuous (fun q => missing (weight K B q)) :=
  (Real.continuous_mul_log.comp (total_cont K B)).sub (continuous_finsetSum _ fun x _ =>
    Real.continuous_mul_log.comp (weight_cont K B x))

theorem total_mass : (∫ q, total (weight K B q) ∂Draw Γ h) = 1 := by
  unfold total
  rw [integral_finsetSum]
  · simp only [weight,integral_const_mul,K.mass,mul_one,B.law.total]
  exact fun x _ => (weight_cont _ _ x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def bill := ∫ q, cash (total (weight K B q)) ∂Draw Γ h

def hidden := ∫ q, missing (weight K B q) ∂Draw Γ h

theorem original_bill {p : Probe.Law A} (cal : Calibrated Γ p)
    (pos : ∀ a, 0 < p.w a) : bill (Reader.original cal pos) B = packetPrice B p.w Γ := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  unfold packetTest
  apply congrArg cash
  unfold total avg
  apply sum_congr rfl
  intro x _
  simp only [weight,Reader.likelihood,Reader.original,ContinuousMap.coe_mk,
    div_eq_mul_inv,prod_mul_distrib,prod_inv_distrib,normalizer]
  ring

theorem cash_weight (x : X) :
    (∫ q, cash (weight K B q x) ∂Draw Γ h) =
      cash (B.law.w x) + B.law.w x * (∑ i, K.info (B.request x i)) := by
  have int := (K.continuous (B.request x)).integrable_of_hasCompactSupport
    (μ:=Draw Γ h) (HasCompactSupport.of_compactSpace _)
  have pay : Integrable (fun q => cash (K.likelihood (B.request x) q)) (Draw Γ h) := (Real.continuous_mul_log.comp (K.continuous (B.request x))).integrable_of_hasCompactSupport
    (μ:=Draw Γ h) (HasCompactSupport.of_compactSpace _)
  simp_rw [weight,cash_mul]
  rw [integral_add (int.const_mul _) (pay.const_mul _),integral_const_mul,integral_const_mul,
    K.mass,mul_one,K.cash_split]

theorem bill_split :
    bill K B = hidden K B + (∑ x, cash (B.law.w x)) +
      avg B.law (fun x => ∑ i, K.info (B.request x i)) := by
  have int : Integrable (fun q => cash (total (weight K B q))) (Draw Γ h) := (Real.continuous_mul_log.comp (total_cont K B)).integrable_of_hasCompactSupport
    (μ:=Draw Γ h) (HasCompactSupport.of_compactSpace _)
  have pay (x : X) : Integrable (fun q => cash (weight K B q x)) (Draw Γ h) :=
    (Real.continuous_mul_log.comp (weight_cont K B x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold bill hidden missing
  rw [integral_sub int (integrable_finsetSum _ (fun x _ => pay x)),
    integral_finsetSum _ (fun x _ => pay x)]
  simp only [cash_weight,sum_add_distrib,avg]
  ring

#print axioms bill_split
end Response.ERLower.Information
