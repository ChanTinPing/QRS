module

public import SATEnergyCountableReadFiltration
@[expose] public section

/-! An endogeny interface for the *discrete* shape filtration: a decaying
stationary conditional-variance estimate makes the field measurable from all
bare shapes. This does not use convergence of a non-stationary recursion. -/
noncomputable section
open scoped Classical BigOperators MeasureTheory ENNReal Topology
open MeasureTheory Set Filter Function
namespace Response.SATModel.EnergyBridge

variable {Ω : Type} [MeasurableSpace Ω] {R : ℕ → Type}
  [∀ n,MeasurableSpace (R n)] [∀ n,Countable (R n)] [∀ n,MeasurableSingletonClass (R n)]
  (read : (n : ℕ) → Ω → R n) (hr : ∀ n,Measurable (read n))
  (hmore : ∀ i j,i≤j → ∃ p : R j → R i,read i=p ∘ read j)
  (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Integrable f μ)
  (hf₁ : ∀ x,‖f x‖≤1)

omit [IsProbabilityMeasure μ] in
include hr hf in
theorem readMean_variance_to_eLpNorm (n : ℕ)
    (hg : Integrable (fun x => (finiteReadMean μ (read n) f (read n x)-f x)^2) μ) :
    eLpNorm (fun x => finiteReadMean μ (read n) f (read n x)-f x) 2 μ =
      (ENNReal.ofReal (∫ x,(finiteReadMean μ (read n) f (read n x)-f x)^2 ∂μ)) ^ (1/2:ℝ) := by
  let g := fun x => finiteReadMean μ (read n) f (read n x)-f x
  have hm : AEStronglyMeasurable g μ :=
    ((measurable_of_countable (finiteReadMean μ (read n) f)).comp (hr n)).aestronglyMeasurable.sub
      hf.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun x => sq_nonneg _)]
  apply lintegral_congr
  intro x
  simp only [ENNReal.rpow_ofNat,Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  rfl

include hr hmore hf hf₁ in
theorem field_eq_fullRead_of_variance_limit
    (hg : ∀ n,Integrable (fun x => (finiteReadMean μ (read n) f (read n x)-f x)^2) μ)
    (hV : Tendsto (fun n => ∫ x,(finiteReadMean μ (read n) f (read n x)-f x)^2 ∂μ) atTop (𝓝 0)) :
    f =ᵐ[μ] μ[f | (inferInstance : MeasurableSpace ((k : ℕ) → R k)).comap (fun x k => read k x)] := by
  let a := fun n x => finiteReadMean μ (read n) f (read n x)
  let g := μ[f | (inferInstance : MeasurableSpace ((k : ℕ) → R k)).comap (fun x k => read k x)]
  have h₁ : Tendsto (fun n => eLpNorm (a n-f) 1 μ) atTop (𝓝 0) := by
    have hp : Tendsto (fun n => (ENNReal.ofReal (∫ x,(a n x-f x)^2 ∂μ))^(1/2:ℝ)) atTop (𝓝 0) := by
      have hCont : Continuous (fun x : ℝ => ENNReal.ofReal x^(1/2:ℝ)) :=
        ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal
      simpa only [Function.comp_def, a, ENNReal.ofReal_zero,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<1/2)]
        using hCont.continuousAt.tendsto.comp hV
    have h₂ : Tendsto (fun n => eLpNorm (a n-f) 2 μ) atTop (𝓝 0) :=
      hp.congr (fun n => (readMean_variance_to_eLpNorm read hr μ f hf n (hg n)).symm)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
      (fun _ => bot_le) (fun n => eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  have h₂ : Tendsto (fun n => eLpNorm (a n-g) 1 μ) atTop (𝓝 0) :=
    tendsto_countableReadMean_full read hr hmore μ f hf hf₁
  have hTri (n : ℕ) : eLpNorm (f-g) 1 μ ≤ eLpNorm (a n-f) 1 μ+eLpNorm (a n-g) 1 μ := by
    have he : f-g= -(a n-f)+(a n-g) := by ext x; simp only [Pi.sub_apply,Pi.neg_apply,Pi.add_apply]; ring
    rw [he]
    have hh := eLpNorm_add_le (f := -(a n-f)) (g := a n-g) (μ:=μ) (p:=1) le_rfl
    simpa only [eLpNorm_neg] using hh
  have hsum : Tendsto (fun n => eLpNorm (a n-f) 1 μ+eLpNorm (a n-g) 1 μ) atTop (𝓝 0) := by
    simpa only [add_zero] using h₁.add h₂
  have hzero : eLpNorm (f-g) 1 μ=0 :=
    le_antisymm (ge_of_tendsto hsum (.of_forall hTri)) bot_le
  rw [eLpNorm_eq_zero_iff one_ne_zero] at hzero
  exact hzero.mono (fun x hx => sub_eq_zero.mp hx)

#print axioms readMean_variance_to_eLpNorm
#print axioms field_eq_fullRead_of_variance_limit
end Response.SATModel.EnergyBridge