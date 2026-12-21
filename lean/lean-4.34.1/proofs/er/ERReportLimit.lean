module

public import ERReportPush
public import Mathlib.MeasureTheory.Measure.Prokhorov
@[expose] public section

/-! Compactness consumes the actual residual and the sign on fixed reports
without assuming that the sequence of empirical channels itself converges. -/
open scoped BoundedContinuousFunction Topology Classical
open Filter MeasureTheory
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A T : Type} [Fintype A] [Fintype T]
variable {I : T → Type} [∀ t, Fintype (I t)]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

theorem score_upper_of_residual (socket : T → ℝ) (hs : ∀ t, 0 ≤ socket t)
    (raw : (t : T) → C(I t → Posterior A,A → ℝ)) (hn : ∀ t x a, 0 ≤ raw t x a)
    (fallback : Posterior A) (score : Channel A → ℝ) (hscore : Continuous score)
    (u : ℕ → ProbabilityMeasure (Channel A))
    (hres : ∀ (j : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ),
      Tendsto (fun n => ∫ Γ, residual socket raw
        (clippedMonomial j) Γ * g Γ ∂(u n : Measure (Channel A))) atTop (𝓝 0))
    (hsign : ∀ Γ, updateMeasure socket raw hn fallback Γ = (Γ : Measure (Posterior A)) →
      score Γ ≤ 0) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, (∫ Γ, score Γ ∂(u n : Measure (Channel A))) ≤ ε := by
  intro ε hε
  let U (ν : ProbabilityMeasure (Channel A)) := ∫ Γ, score Γ ∂(ν : Measure (Channel A))
  change ∀ᶠ n in atTop, U (u n) ≤ ε
  by_contra hc
  let B := {n : ℕ | ε < U (u n)}
  let D := (atTop : Filter ℕ) ⊓ 𝓟 B
  have hfreq : ∃ᶠ n in atTop, ε < U (u n) := by
    rw [Filter.Frequently]
    simpa only [not_lt] using hc
  have hD : NeBot D := frequently_iff_neBot.mp hfreq
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace (map u D)
  let K := D ⊓ comap u (𝓝 μ)
  have hK : NeBot K := by
    rw [← map_neBot_iff u, show map u K = map u D ⊓ 𝓝 μ from Filter.push_pull u D (𝓝 μ),
      inf_comm]
    exact hμ
  have hkD : K ≤ D := inf_le_left
  have ht : K ≤ (atTop : Filter ℕ) := hkD.trans inf_le_left
  have hlim : Tendsto u K (𝓝 μ) := tendsto_iff_comap.mpr inf_le_right
  have hfix := ae_weighted_fixed_of_multiplier_residual hlim socket hs raw hn fallback
    (fun j g => (hres j g).mono_left ht)
  have hS : U μ ≤ 0 := integral_nonpos_of_ae (hfix.mono hsign)
  let G : (Channel A) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨score,hscore⟩
  have hU : Tendsto (fun n => U (u n)) K (𝓝 (U μ)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) G
  have hE : ∀ᶠ n in K, ε ≤ U (u n) :=
    ((eventually_mem_principal B).filter_mono (hkD.trans inf_le_right)).mono
      (fun n hn => le_of_lt (show ε < U (u n) from hn))
  linarith only [hS,ge_of_tendsto hU hE,hε]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.score_upper_of_residual
