module

public import ERPriceJensen
@[expose] public section

/-! Mixtures of input laws observed through a common reader. -/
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

def blend : Probe.Law X where
  w x := ∫ u, (P u).w x ∂μ
  nonneg x := integral_nonneg fun u => (P u).nonneg x
  total := by
    rw [← integral_finsetSum _ (fun x _ => (cp x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    simp [Probe.Law.total]

theorem blend_avg (f : X → ℝ) :
    avg (blend μ P cp) f = ∫ u, avg (P u) f ∂μ := by
  unfold avg
  have int (x) : Integrable (fun u => (P u).w x * f x) μ :=
    ((cp x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _
  rw [integral_finsetSum _ (fun x _ => int x)]
  simp only [blend,integral_mul_const]

def observe (p : Probe.Law X) : Packet A X h := ⟨p,req⟩

theorem blend_weight (q : Fin h → Posterior A) (x : X) :
    weight K (observe req (blend μ P cp)) q x =
      ∫ u, weight K (observe req (P u)) q x ∂μ := by
  simp only [weight,observe,blend,integral_mul_const]

theorem blend_total (q : Fin h → Posterior A) :
    total (weight K (observe req (blend μ P cp)) q) =
      ∫ u, total (weight K (observe req (P u)) q) ∂μ :=
  blend_avg μ P cp (fun x => K.likelihood (req x) q)

omit [CompactSpace U] [MeasurableSpace U] [BorelSpace U] in
include cp in
theorem blend_cont (x : X) :
    Continuous (fun z : U × (Fin h → Posterior A) => weight K (observe req (P z.1)) z.2 x) :=
  ((cp x).comp continuous_fst).mul ((K.continuous (req x)).comp continuous_snd)

omit [CompactSpace U] [MeasurableSpace U] [BorelSpace U] in
include cp in
theorem blend_single (q : Fin h → Posterior A) (x : X) :
    Continuous (fun u => weight K (observe req (P u)) q x) :=
  (cp x).mul (continuous_const (y := K.likelihood (req x) q))

#print axioms blend_total
end Response.ERLower.Information
