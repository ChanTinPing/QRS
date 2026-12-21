module

public import ERPriceCalibration
@[expose] public section

/-! Compactness along any sequence of late rows. The comparison at
a fixed channel can have a cutoff-dependent allowance. -/
noncomputable section
namespace Response.ERLower.ReportFixed
open Filter Finset Response.ER Response.ER.Probe Response.SATGraph
open scoped Classical Topology

open MeasureTheory
open scoped BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

open Macro

variable {d : ℝ} {k l : ℕ} (hd : 0 < d) (π : Stars l A k) (rev : A → A)

def vanishing {X : Type} (F : Filter X) (u : X → ProbabilityMeasure (Channel A)) :=
  ∀ (j : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ),
    Tendsto (fun n => ∫ Γ, residual (socketWeight hd) (macroRaw hd π rev)
      (clippedMonomial j) Γ * g Γ ∂(u n).val) F (𝓝 0)

theorem eventual_score (fallback : Posterior A) (score : Channel A → ℝ)
    (cont : Continuous score) {α β : ℝ} (slack : α < β)
    (sign : ∀ Γ, Calibrated Γ (marginal hd π) →
      macroUpdate hd π rev fallback Γ = Γ.val → score Γ ≤ α)
    {X : Type} {F : Filter X} (u : X → ProbabilityMeasure (Channel A))
    (ok : ∀ i a, (∫ Γ, bias (marginal hd π) a Γ ∂(u i).val) = 0)
    (res : vanishing hd π rev F u) :
    ∀ᶠ i in F, (∫ Γ, score Γ ∂(u i).val) ≤ β := by
  let U := fun μ : ProbabilityMeasure (Channel A) => ∫ Γ, score Γ ∂μ.val
  change ∀ᶠ i in F, U (u i) ≤ β
  by_contra fail
  let bad := {i | β < U (u i)}
  let D := F ⊓ 𝓟 bad
  have freq : ∃ᶠ i in F, β < U (u i) := by
    rw [Filter.Frequently]
    simpa only [not_lt] using fail
  have nD : NeBot D := frequently_mem_iff_neBot.mp freq
  obtain ⟨μ,hμ⟩ := exists_clusterPt_of_compactSpace (map u D)
  let K := D ⊓ comap u (𝓝 μ)
  have nK : NeBot K := by
    rw [← map_neBot_iff u,show map u K = map u D ⊓ 𝓝 μ from Filter.push_pull u D (𝓝 μ),
      inf_comm]
    exact hμ
  have sub : K ≤ D := inf_le_left
  have lim : Tendsto u K (𝓝 μ) := tendsto_iff_comap.mpr inf_le_right
  have fix := ae_macro_fixed_of_residual hd π rev fallback lim
    (fun j g => (res j g).mono_left (sub.trans inf_le_left))
  have cal := limit_calibration _ lim ok
  have prob : IsProbabilityMeasure μ.val := μ.property
  let f : Channel A →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨score,cont⟩
  have hi : U μ ≤ α := by
    have le : ∀ᵐ Γ ∂μ.val, score Γ ≤ α := by
      filter_upwards [cal,fix] with Γ h₁ h₂
      exact sign Γ h₁ h₂
    have hi : Integrable score μ.val := f.integrable μ.val
    simpa [U] using integral_mono_ae hi (integrable_const α) le
  have tend : Tendsto (fun i => U (u i)) K (𝓝 (U μ)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim f
  have lo : ∀ᶠ i in K, β ≤ U (u i) :=
    ((eventually_mem_principal bad).filter_mono (sub.trans inf_le_right)).mono
      (fun i h => (show β < U (u i) from h).le)
  exact (not_le.mpr slack) ((ge_of_tendsto tend lo).trans hi)

#print axioms eventual_score
end Response.ERLower.ReportFixed
