module

public import ERPriceCondition
@[expose] public section

/-! The price deficit under mixing is bounded by the entropy of
the original finite letter experiment, independently of the reader. -/
noncomputable section
namespace Response.ERLower.Information
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph ReportFixed
open scoped Classical Topology

variable {X U : Type} [Fintype X] [TopologicalSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U] (μ : Measure U) [IsProbabilityMeasure μ]

variable (P : U → Probe.Law X) (cp : ∀ x, Continuous (fun u => (P u).w x))
    {A : Type} [Fintype A] {Γ : Channel A} {h : ℕ}
    (K : Reader Γ) (req : X → Fin h → A)

local instance : IsProbabilityMeasure Γ.val := Γ.property

variable [SecondCountableTopology U]

def priorCost (p : Probe.Law X) := ∑ x, cash (p.w x)

omit [CompactSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U] in
include cp in
theorem prior_cont : Continuous (fun u => priorCost (P u)) :=
  continuous_finsetSum _ fun x _ => Real.continuous_mul_log.comp (cp x)

variable [T2Space U]

omit [MeasurableSpace U] [BorelSpace U] in
include cp in
theorem bill_cont : Continuous (fun u => bill K (observe req (P u))) := by
  have cf : Continuous (fun z : U × (Fin h → Posterior A) =>
      cash (total (weight K (observe req (P z.1)) z.2))) :=
    Real.continuous_mul_log.comp (continuous_finsetSum _ (fun x _ => blend_cont P cp K req x))
  unfold bill
  simpa using continuous_parametric_integral_of_continuous (μ:=Draw Γ h)
    (f:=fun u q => cash (total (weight K (observe req (P u)) q))) cf isCompact_univ

theorem blend_lower :
    (∫ u, bill K (observe req (P u)) ∂μ) - (∫ u, priorCost (P u) ∂μ) ≤
      bill K (observe req (blend μ P cp)) - priorCost (blend μ P cp) := by
  let f (x : X) := ∑ i, K.info (req x i)
  have ih : Integrable (fun u => hidden K (observe req (P u))) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    unfold hidden
    simpa using continuous_parametric_integral_of_continuous (μ:=Draw Γ h)
      (f:=fun u q => missing (weight K (observe req (P u)) q))
      (missing_continuous (blend_cont P cp K req)) isCompact_univ
  have ip := (prior_cont P cp).integrable_of_hasCompactSupport
    (μ:=μ) (HasCompactSupport.of_compactSpace _)
  have ia : Integrable (fun u => avg (P u) f) μ :=
    (continuous_finsetSum _ fun x _ => (cp x).mul (continuous_const (y:=f x))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun u => hidden K (observe req (P u)) + priorCost (P u)) μ := ih.add ip
  have eq (p : Probe.Law X) :
      bill K (observe req p) = hidden K (observe req p) + priorCost p + avg p f :=
    bill_split K _
  simp_rw [eq]
  rw [integral_add hi ia,integral_add ih ip,blend_avg]
  linarith only [blend_hidden μ P cp K req]

#print axioms blend_lower
end Response.ERLower.Information
