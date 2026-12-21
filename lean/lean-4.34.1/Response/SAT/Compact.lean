module

public import Response.SAT.Maximum
@[expose] public section
open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace Response.SAT

variable {ρ : ER.Law} {μ : ChannelLaw}

theorem paired_moment (hm : Calibrated ρ μ)
    (hp : 0 < ∫ x, x.val * x.val ∂ρ.toMeasure) (s t : ℕ) :
    0 < mixed μ s t := by
  rw [← (hm _ continuous_subtypeVal).2] at hp
  have hf : Integrable (fun z : Input => z.2.val*z.1.val) μ.toMeasure :=
    (show Continuous (fun z : Input => z.2.val*z.1.val) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (mono s t) μ.toMeasure :=
    (show Continuous (mono s t) by unfold mono; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_pos_iff_support_of_nonneg (fun z =>
    mul_nonneg z.2.property.1 z.1.property.1) hf] at hp
  rw [mixed,integral_pos_iff_support_of_nonneg (f := mono s t) (fun z =>
    mul_nonneg (pow_nonneg z.2.property.1 _) (pow_nonneg z.1.property.1 _)) hg]
  apply lt_of_lt_of_le hp
  apply measure_mono
  intro z hz
  change z.2.val*z.1.val ≠ 0 at hz
  exact mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul hz))
    (pow_ne_zero _ (right_ne_zero_of_mul hz))

theorem channel_compact (ρ : ER.Law) : IsCompact {μ | Calibrated ρ μ} := by
  apply IsClosed.isCompact
  simp only [Calibrated,Set.ofPred_forall]
  apply isClosed_iInter
  intro g
  apply isClosed_iInter
  intro hg
  have test (f : Input → ℝ) (hf : Continuous f) :
      Continuous (fun ν : ChannelLaw => ∫ z, f z ∂ν.toMeasure) :=
    ProbabilityMeasure.continuous_integral
      (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩)
  rw [Set.ofPred_and]
  exact (isClosed_eq (test _ (hg.comp continuous_fst)) continuous_const).inter
    (isClosed_eq (test _ ((continuous_subtypeVal.comp continuous_snd).mul
      (hg.comp continuous_fst))) continuous_const)
structure Regions (ρ : ER.Law) (T : ChannelLaw → ChannelLaw)
    (score price : ChannelLaw → ℝ) : Prop where
  null : ∀ μ, Calibrated ρ μ → μ = T μ → mixed μ 2 0 ≤ 0.315 → score μ ≤ 0
  middle : ∀ μ, Calibrated ρ μ → μ = T μ → 0.315 ≤ mixed μ 2 0 →
    mixed μ 2 0 ≤ 0.383 → score μ < 0
  full : ∀ μ, Calibrated ρ μ → μ = T μ → 0.368 ≤ mixed μ 2 0 → price μ ≤ 0.74 → score μ ≤ 0
  bridge : ∀ μ, Calibrated ρ μ → μ = T μ → 0.383 ≤ mixed μ 2 0 →
    mixed μ 2 0 ≤ 0.393 → 0.74 ≤ price μ → score μ < 0
  high : ∀ μ, Calibrated ρ μ → μ = T μ → 0.390 ≤ mixed μ 2 0 → 0.74 ≤ price μ → score μ < 0

theorem no_gain {ρ : ER.Law} {T : ChannelLaw → ChannelLaw}
    {score price : ChannelLaw → ℝ} {rate : ℝ}
    (hp : 0 < ∫ x, x.val * x.val ∂ρ.toMeasure)
    (hl : 0 < rate)
    (hc : ContinuousOn score {μ | Calibrated ρ μ})
    (ht : ∀ μ, Calibrated ρ μ → Calibrated ρ (T μ))
    (hd : ∀ μ, Calibrated ρ μ → ∃ D : ℝ, ∃ path : ℝ → ChannelLaw, path 0 = μ ∧
      (∀ x, 0 < x → x ≤ 1 → Calibrated ρ (path x)) ∧
      HasSum (drift μ (T μ)) D ∧
      HasDerivWithinAt (score ∘ path) (4*rate*D) (Set.Ioi 0) 0)
    (h : Regions ρ T score price) (ν : ChannelLaw) (hn : Calibrated ρ ν) :
    score ν ≤ 0 := by
  obtain ⟨μ,hm,hmax⟩ := (channel_compact ρ).exists_isMaxOn ⟨ν,hn⟩ hc
  obtain ⟨D,path,h0,hw,hs,hf⟩ := hd μ hm
  have he : μ = T μ := by
    refine stationary hm (ht μ hm) (fun s t => paired_moment hm hp _ _) hl hs hf ?_
    intro x hx hx'
    simp only [Function.comp_apply,h0]
    exact hmax (hw x hx hx')
  apply le_trans (hmax hn)
  rcases le_total (mixed μ 2 0) 0.315 with h₀|h₀
  · exact h.null μ hm he h₀
  rcases le_total (mixed μ 2 0) 0.383 with h₁|h₁
  · exact (h.middle μ hm he h₀ h₁).le
  rcases le_total (price μ) 0.74 with h₂|h₂
  · exact h.full μ hm he (by linarith) h₂
  rcases le_total (mixed μ 2 0) 0.393 with h₃|h₃
  · exact (h.bridge μ hm he h₁ h₃ h₂).le
  exact (h.high μ hm he (by linarith) h₂).le
end Response.SAT
#print axioms Response.SAT.no_gain

