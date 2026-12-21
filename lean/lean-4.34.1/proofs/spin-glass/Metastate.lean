module

public import MetastateClusters
public import MetastateReversal
public import MetastateMass
public import MetastateCov
public import MetastateTilt
public import MetastateTail
@[expose] public section

/-!
# The conditional law of actual Gibbs limits

The subsequence for weak convergence of the joint law is deterministic.
For almost every disorder, every point of the conditional topological
support is reached by a further subsequence, which can depend on both
the sample and the point. The Gibbs equations hold at conditional almost
every point. The conditional mass of asymmetric states is deterministic
for a fixed joint limit.
-/

namespace FVGibbs.Metastate
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

abbrev JointLaw := ProbabilityMeasure (Ω × State)
abbrev conditional (ρ : JointLaw) := (ρ : Measure (Ω × State)).condKernel

structure Result (ν : Measure ℝ) (β σ : ℝ) (j : Selection) (u : ℕ → ℕ)
    (ρ : JointLaw) : Prop where
  marginal : (ρ : Measure (Ω × State)).fst = μ ν
  disintegration : μ ν ⊗ₘ conditional ρ = (ρ : Measure (Ω × State))
  second : (1:ℝ)/2 ≤ ∫ ω, ∫ p, code p [0]^2 ∂conditional ρ ω ∂μ ν
  tail : ∀ (i : ℤ) (r : ℕ) (ε : ℝ), 0 < ε →
    (∫ z, (z.2 : Measure Config).real (bad β σ z.1 i r ε) ∂(ρ : Measure (Ω × State))) ≤
      FVTail.tail ν β σ r / ε^2 + Real.sqrt (FVTail.tail ν β σ r / 2)
  covariance : ∀ᵐ z ∂(μ ν).prod (μ ν), ∀ F : Finset Key,
    conditional ρ (resample F z.1 z.2) = (conditional ρ z.1).map (T β σ F z.1 z.2)
  sample : ∃ a : ℝ≥0∞, 1/2 ≤ a ∧ ∀ᵐ ω ∂μ ν,
    conditional ρ ω Asym = a ∧
    (∀ p ∈ (conditional ρ ω).support, ∃ v : ℕ → ℕ, StrictMono v ∧
      Tendsto (fun n => plus β σ j (u (v n)) ω) atTop (𝓝 p)) ∧
    (∀ᵐ p ∂conditional ρ ω, IsLimit β σ j ω p ∧ Gibbs β σ ω p) ∧
    (FVChaos.Symmetric ν → (conditional ρ ω).map reverse = conditional ρ ω)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {σ β : ℝ} {j : Selection}
    {u : ℕ → ℕ} {ρ : JointLaw}

/-- Simultaneous properties for any fixed joint weak limit. -/
theorem properties (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hb : 0 < β)
    (w : Witness ν σ β j) (hu : StrictMono u)
    (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ)) :
    Result ν β σ j u ρ := by
  have hf := first_marginal ht
  obtain ⟨hl,ha⟩ := mass_lower w hu ht
  obtain ⟨hc,a,ha',he⟩ := covariance_mass hf hu ht (act β σ w.middle) ha
  have hr : ∀ᵐ ω ∂μ ν, FVChaos.Symmetric ν →
      (conditional ρ ω).map reverse = conditional ρ ω := by
    by_cases h : FVChaos.Symmetric ν
    · exact (conditional_reversal hs hm hv w.middle h hu ht).mono fun _ hx _ => hx
    · exact ae_of_all _ fun _ h' => (h h').elim
  refine ⟨hf,?_,hl.trans_eq (integral_code hf),?_,ae_all_iff.mpr hc,a,ha',?_⟩
  · rw [← hf]
    exact Measure.disintegrate _ _
  · exact fun i r _ he => maximal_tail w hu ht hi hm hv hs hb i r he
  filter_upwards [he,support_cluster ht,
    conditional_gibbs hm hv hs w.middle (FVTail.bound hi hm hv hs hb j) hu ht,hr]
    with ω h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem on_witness (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hb : 0 < β)
    (w : Witness ν σ β j) :
    ∃ (u : ℕ → ℕ) (ρ : JointLaw), StrictMono u ∧
      Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ) ∧ Result ν β σ j u ρ := by
  obtain ⟨ρ,u,hu,ht⟩ := joint_limit ν β σ j
  exact ⟨u,ρ,hu,ht,properties hi hm hv hs hb w hu ht⟩

theorem threshold (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hu : σ < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ β ≥ B, ∃ j : Selection,
      Witness ν σ β j ∧ (∀ᵐ ω ∂μ ν, Limits β σ j ν ω) ∧
      ∃ (u : ℕ → ℕ) (ρ : JointLaw), StrictMono u ∧
        Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ) ∧ Result ν β σ j u ρ := by
  obtain ⟨B,hB,h⟩ := theorem_five hi hm hv hs hu
  refine ⟨B,hB,?_⟩
  intro β hβ
  obtain ⟨j,w,_,hw⟩ := h β hβ
  exact ⟨j,w,hw,on_witness hi hm hv hs (zero_lt_one.trans_le (hB.trans hβ)) w⟩

theorem gaussian_threshold (hs : 1/2 < σ) (hu : σ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ β > B, ∃ j : Selection,
      Witness (gaussianReal 0 1) σ β j ∧
      (∀ n, 2 ≤ ∫ ω, WeakUniqueness.contrast project β σ j n ω ^ 2 ∂μ (gaussianReal 0 1)) ∧
      (∀ᵐ ω ∂μ (gaussianReal 0 1), Limits β σ j (gaussianReal 0 1) ω) ∧
      ∃ (u : ℕ → ℕ) (ρ : JointLaw), StrictMono u ∧
        Tendsto (fun n => joint (gaussianReal 0 1) β σ j (u n)) atTop (𝓝 ρ) ∧
        Result (gaussianReal 0 1) β σ j u ρ := by
  obtain ⟨B,hB,h⟩ := gaussian_witness hs hu
  refine ⟨B,hB,?_⟩
  intro β hβ
  obtain ⟨j,w,hw⟩ := h β hβ
  exact ⟨j,w,hw,on_exhaustion gaussian_integrable gaussian_centered gaussian_variance hs
    (hB.trans hβ) w, on_witness gaussian_integrable gaussian_centered gaussian_variance hs
      (hB.trans hβ) w⟩

omit [IsProbabilityMeasure ν] in
/-- At the very same deterministic subsequence used for the joint law,
at least one asymmetric Gibbs state belongs to the conditional support.
In the symmetric case its reversal belongs to that support as well. -/
theorem Result.asymmetric (h : Result ν β σ j u ρ) :
    ∀ᵐ ω ∂μ ν, ∃ p ∈ (conditional ρ ω).support,
      reverse p ≠ p ∧ Gibbs β σ ω p ∧ Gibbs β σ ω (reverse p) ∧
      (∃ v : ℕ → ℕ, StrictMono v ∧
        Tendsto (fun n => plus β σ j (u (v n)) ω) atTop (𝓝 p)) ∧
      (FVChaos.Symmetric ν → reverse p ∈ (conditional ρ ω).support ∧
        ∃ w : ℕ → ℕ, StrictMono w ∧
          Tendsto (fun n => plus β σ j (u (w n)) ω) atTop (𝓝 (reverse p))) := by
  obtain ⟨a,ha,he⟩ := h.sample
  filter_upwards [he] with ω hω
  obtain ⟨hm,hc,hg,hr⟩ := hω
  have hs : ∀ᵐ p ∂conditional ρ ω, p ∈ (conditional ρ ω).support := Measure.support_mem_ae
  have hv : ∀ᵐ p ∂conditional ρ ω,
      FVChaos.Symmetric ν → reverse p ∈ (conditional ρ ω).support := by
    by_cases hy : FVChaos.Symmetric ν
    · have ht : ∀ᵐ p ∂(conditional ρ ω).map reverse, p ∈ (conditional ρ ω).support := by
        rw [hr hy]
        exact hs
      exact (ae_of_ae_map continuous_reverse.measurable.aemeasurable ht).mono fun _ hp _ => hp
    · exact ae_of_all _ fun _ hy' => (hy hy').elim
  by_contra he'
  have hn : conditional ρ ω Asym = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hg,hs,hv] with p h₁ h₂ h₃
    intro hp
    exact he' ⟨p,h₂,hp,h₁.2,reverse_gibbs h₁.2,hc p h₂,fun hy =>
      ⟨h₃ hy,hc _ (h₃ hy)⟩⟩
  rw [hm] at hn
  exact (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞) < 1/2) ha).ne' hn

end
end FVGibbs.Metastate
