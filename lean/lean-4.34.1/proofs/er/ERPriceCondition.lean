module

public import ERPriceBlend
@[expose] public section

/-! Refining the hidden scalar data increases the averaged price,
but decreases the residual letter entropy. -/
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

theorem exchange (F : U → (Fin h → Posterior A) → ℝ)
    (cf : Continuous (Function.uncurry F)) :
    (∫ u, ∫ q, F u q ∂Draw Γ h ∂μ) = ∫ q, ∫ u, F u q ∂μ ∂Draw Γ h :=
  integral_integral_swap (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

omit [SecondCountableTopology U] in
private theorem continuous_exchange
    (F : U → (Fin h → Posterior A) → ℝ) (cf : Continuous (Function.uncurry F)) :
    Continuous (fun q => ∫ u, F u q ∂μ) := by
  have hswap : Continuous (fun z : (Fin h → Posterior A) × U => F z.2 z.1) :=
    cf.comp continuous_swap
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := μ) (f := fun q u => F u q) hswap isCompact_univ

theorem blend_upper :
    bill K (observe req (blend μ P cp)) ≤ ∫ u, bill K (observe req (P u)) ∂μ := by
  let F (u : U) (q : Fin h → Posterior A) := cash (total (weight K (observe req (P u)) q))
  have cf : Continuous (Function.uncurry F) :=
    Real.continuous_mul_log.comp (continuous_finsetSum _ (fun x _ => blend_cont P cp K req x))
  have lhs : Continuous (fun q => cash (total (weight K (observe req (blend μ P cp)) q))) :=
    Real.continuous_mul_log.comp (total_cont K _)
  have rhs : Continuous (fun q => ∫ u, F u q ∂μ) :=
    continuous_exchange μ F cf
  refine le_trans ?_ (exchange μ F cf).symm.le
  refine integral_mono (lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun q => ?_
  dsimp only
  rw [blend_total]
  exact cash_avg μ (continuous_finsetSum _ fun x _ => blend_single P cp K req q x)
    (fun u => sum_nonneg fun x _ => weight_nn _ _ _ _)

theorem blend_hidden :
    (∫ u, hidden K (observe req (P u)) ∂μ) ≤ hidden K (observe req (blend μ P cp)) := by
  let F (u : U) (q : Fin h → Posterior A) := missing (weight K (observe req (P u)) q)
  have cf : Continuous (Function.uncurry F) := missing_continuous (blend_cont P cp K req)
  have lhs : Continuous (fun q => ∫ u, F u q ∂μ) :=
    continuous_exchange μ F cf
  let G (q : Fin h → Posterior A) := missing (weight K (observe req (blend μ P cp)) q)
  have hi : Integrable (fun q => ∫ u, F u q ∂μ) (Draw Γ h) :=
    lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG : Continuous G := missing_cont K _
  have hj : Integrable G (Draw Γ h) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt (q : Fin h → Posterior A) : (∫ u, F u q ∂μ) ≤ G q := by
    have eq : weight K (observe req (blend μ P cp)) q =
        fun x => ∫ u, weight K (observe req (P u)) q x ∂μ := funext (blend_weight μ P cp K req q)
    change (∫ u, missing (weight K (observe req (P u)) q) ∂μ) ≤
      missing (weight K (observe req (blend μ P cp)) q)
    rw [eq]
    exact missing_avg μ (blend_single P cp K req q) (fun u x => weight_nn K (observe req (P u)) q x)
  have hswap : (∫ u, hidden K (observe req (P u)) ∂μ) = ∫ q, ∫ u, F u q ∂μ ∂Draw Γ h :=
    exchange μ F cf
  rw [hswap]
  exact integral_mono hi hj hpt

#print axioms blend_upper
#print axioms blend_hidden
end Response.ERLower.Information
