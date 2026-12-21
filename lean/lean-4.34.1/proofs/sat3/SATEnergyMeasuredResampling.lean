module

public import SATEnergyStationaryReplicas
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
@[expose] public section

/-! Refreshing a single coordinate under the physical finite iid product
does not change a measurable bounded test. This is the measured
counterpart of the finite-table tensor-refresh lemma. -/
noncomputable section
open scoped Classical BigOperators
open MeasureTheory
namespace Response.SATModel.EnergyBridge

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem uniformBound_integrable (f : Ω → ℝ) (hf : Measurable f) {K : ℝ}
    (hK : ∀ x,‖f x‖≤K) : Integrable f μ :=
  (integrable_const K).mono' hf.aestronglyMeasurable (.of_forall hK)

theorem uniformBound_integral (f : Ω → ℝ) (hf : Measurable f) {K : ℝ}
    (hK : ∀ x,‖f x‖≤K) : ‖∫ x,f x ∂μ‖≤K := by
  refine (norm_integral_le_integral_norm f).trans ?_
  exact (integral_mono (uniformBound_integrable μ _ hf.norm (fun x => by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hK x)) (integrable_const K) hK).trans_eq (by simp)

variable {n : ℕ} (i : Fin (n+1))

def actualIntegrateAt (f : (Fin (n+1)→Ω) → ℝ) (a : Fin (n+1)→Ω) : ℝ :=
  ∫ x,f (Function.update a i x) ∂μ

theorem actualIntegrateAt_measurable (f : (Fin (n+1)→Ω) → ℝ) (hf : Measurable f) :
    Measurable (actualIntegrateAt μ i f) := by
  have h : Measurable (fun p : (Fin (n+1)→Ω)×Ω => f (Function.update p.1 i p.2)) :=
    hf.comp measurable_update'
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem actualIntegrateAt_bound (f : (Fin (n+1)→Ω) → ℝ) (hf : Measurable f) {K : ℝ}
    (hK : ∀ a,‖f a‖≤K) (a : Fin (n+1)→Ω) :
    ‖actualIntegrateAt μ i f a‖≤K :=
  uniformBound_integral μ _ (hf.comp (measurable_update (a:=i) a)) (fun _ => hK _)

omit [IsProbabilityMeasure μ] in
theorem actualIntegrateAt_update (f : (Fin (n+1)→Ω) → ℝ) (a : Fin (n+1)→Ω) (x : Ω) :
    actualIntegrateAt μ i f (Function.update a i x)=actualIntegrateAt μ i f a := by
  unfold actualIntegrateAt
  simp [Function.update_idem]

theorem actualTensor_refresh (f : (Fin (n+1)→Ω) → ℝ) (hf : Measurable f) {K : ℝ}
    (hK : ∀ a,‖f a‖≤K) :
    (∫ a,actualIntegrateAt μ i f a ∂piReport μ (n+1)) = ∫ a,f a ∂piReport μ (n+1) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Ω) i
  let T := piReport μ n
  have he : MeasurePreserving e (piReport μ (n+1)) (μ.prod T) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
  have hI (p : Ω × (Fin n→Ω)) (y : Ω) : Function.update (e.symm p) i y=e.symm (y,p.2) := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · change Function.update (e.symm p) i y i=y
      exact Function.update_self i y (e.symm p)
    · ext j
      change Function.update (e.symm p) i y (i.succAbove j)=p.2 j
      rw [Function.update_of_ne (Fin.succAbove_ne i j)]
      exact congrArg (fun q : Ω × (Fin n→Ω) => q.2 j) (e.apply_symm_apply p)
  let g := f ∘ e.symm
  have hg : Measurable g := hf.comp e.symm.measurable
  have hG : Integrable g (μ.prod T) := uniformBound_integrable (μ.prod T) g hg (fun _ => hK _)
  have hh : (fun p : Ω × (Fin n→Ω) => actualIntegrateAt μ i f (e.symm p)) =
      (fun p => ∫ y,g (y,p.2) ∂μ) := by
    funext p
    unfold actualIntegrateAt
    simp_rw [hI]
    rfl
  calc
    _ = ∫ p : Ω×(Fin n→Ω), (∫ y,g (y,p.2) ∂μ) ∂μ.prod T := by
      rw [← hh]
      exact (he.symm.integral_comp' _).symm
    _ = ∫ u, (∫ y,g (y,u) ∂μ) ∂T := by
      have h := integral_fun_snd (μ:=μ) (ν:=T) (fun u => ∫ y,g (y,u) ∂μ)
      simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using h
    _ = ∫ p,g p ∂μ.prod T := (integral_prod_symm _ hG).symm
    _ = _ := he.symm.integral_comp' f

#print axioms actualTensor_refresh
#print axioms actualIntegrateAt_bound
end Response.SATModel.EnergyBridge