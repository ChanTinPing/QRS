module

public import MetastateJoint
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
@[expose] public section

/-! # Asymmetric mass seen by every subsequential joint limit

For plus exteriors the magnetization at zero is half the contrast
between the two signs of the exterior. Its square is a bounded
continuous test of the state and vanishes on symmetric states.
-/

namespace FVGibbs.Metastate
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open scoped Topology ENNReal ProbabilityTheory
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}
  {u : ℕ → ℕ} {ρ : ProbabilityMeasure (Ω × State)}

theorem contrast_code (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) :
    WeakUniqueness.contrast project β σ j n ω = 2 * code (plus β σ j n ω) [0] := by
  let d := project (size n) (left j n) σ ω
  have h : code (plus β σ j n ω) [0] = ChainBoundary.mag β σ 1 (j n) d := by
    have hh (x : SpinChain.Spin (size n)) :
        SpinReweight.bit (left j n) 0 x = SpinChain.sign x (j n) := by
      simp [SpinReweight.bit,left]
    rw [code_plus]
    simp only [FVChaos.mean, SpinReweight.moment, SpinReweight.word, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, hh, ChainBoundary.mag, ChainBoundary.vec, d]
    rfl
  change ChainBoundary.mag β σ 1 (j n) d - ChainBoundary.mag β σ (-1) (j n) d = _
  rw [h,ChainBoundary.flip_mag]
  ring

private theorem code_sq (p : State) : code p [0] ^ 2 ≤ 1 := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (code_bound p _) 2).trans_eq (one_pow 2)

private theorem continuous_sq : Continuous (fun z : Ω × State => code z.2 [0] ^ 2) :=
  ((continuous_apply [0]).comp (continuous_code.comp continuous_snd)).pow 2

private theorem integrable_sq (m : Measure (Ω × State)) [IsProbabilityMeasure m] :
    Integrable (fun z => code z.2 [0] ^ 2) m := by
  refine .of_bound continuous_sq.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact code_sq _

private def observable : BoundedContinuousFunction (Ω × State) ℝ :=
  .mkOfBound ⟨_,continuous_sq⟩ 1 (fun x y => by
    rw [Real.dist_eq, abs_le]
    change -1 ≤ code x.2 [0] ^ 2 - code y.2 [0] ^ 2 ∧
      code x.2 [0] ^ 2 - code y.2 [0] ^ 2 ≤ 1
    constructor <;> linarith [code_sq x.2, code_sq y.2, sq_nonneg (code x.2 [0]),
      sq_nonneg (code y.2 [0])])

theorem second_lower (w : Witness ν σ β j) (hu : StrictMono u)
    (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ)) :
    (1:ℝ)/2 ≤ ∫ z, code z.2 [0]^2 ∂(ρ : Measure (Ω × State)) := by
  have ht' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht observable
  refine ge_of_tendsto ht' ?_
  filter_upwards [hu.tendsto_atTop.eventually w.gap] with n hn
  change (1:ℝ)/2 ≤ ∫ z, code z.2 [0]^2 ∂(joint ν β σ j (u n) : Measure (Ω × State))
  have hm : Measurable (fun ω => (ω, plus β σ j (u n) ω)) :=
    measurable_id.prodMk (measurable_plus β σ j (u n))
  rw [coe_joint, integral_map hm.aemeasurable continuous_sq.aestronglyMeasurable]
  simp only [contrast_code, mul_pow, integral_const_mul] at hn
  linarith only [hn]

theorem second_le_mass (ρ : ProbabilityMeasure (Ω × State)) :
    (∫ z, code z.2 [0]^2 ∂(ρ : Measure (Ω × State))) ≤
      (ρ : Measure (Ω × State)).real {z | z.2 ∈ Asym} := by
  let A : Set (Ω × State) := {z | z.2 ∈ Asym}
  have hm : MeasurableSet A := measurable_asym.preimage measurable_snd
  have h (z : Ω × State) : code z.2 [0] ^ 2 ≤ A.indicator (fun _ => (1:ℝ)) z := by
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      exact code_sq _
    rw [Set.indicator_of_notMem hz]
    have he : reverse z.2 = z.2 := not_not.mp hz
    have he' := code_reverse z.2 [0]
    rw [he] at he'
    simp only [List.length_cons,List.length_nil,zero_add,pow_one,neg_one_mul] at he'
    rw [show code z.2 [0] = 0 by linarith only [he']]
    norm_num
  have hi := integral_mono (integrable_sq (ρ : Measure (Ω × State)))
    ((integrable_const _).indicator hm) h
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one] at hi
  exact hi

theorem mass_lower (w : Witness ν σ β j) (hu : StrictMono u)
    (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ)) :
    (1:ℝ)/2 ≤ (∫ z, code z.2 [0]^2 ∂(ρ : Measure (Ω × State))) ∧
    (1:ℝ≥0∞)/2 ≤ (ρ : Measure (Ω × State)) {z | z.2 ∈ Asym} := by
  have h := second_lower w hu ht
  refine ⟨h, ?_⟩
  have ha := ENNReal.ofReal_le_ofReal (h.trans (second_le_mass ρ))
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one] at ha
  simpa using ha

theorem integral_code (hf : (ρ : Measure (Ω × State)).fst = μ ν) :
    (∫ z, code z.2 [0]^2 ∂(ρ : Measure (Ω × State))) =
      ∫ ω, ∫ p, code p [0]^2 ∂(ρ : Measure (Ω × State)).condKernel ω ∂μ ν := by
  let P : Measure (Ω × State) := ρ
  have he : μ ν ⊗ₘ P.condKernel = P := by rw [← hf]; exact P.disintegrate _
  have hi : Integrable (fun z => code z.2 [0]^2) (μ ν ⊗ₘ P.condKernel) := by
    rw [he]
    exact integrable_sq P
  have hh := Measure.integral_compProd hi
  rw [he] at hh
  exact hh

end
end FVGibbs.Metastate
