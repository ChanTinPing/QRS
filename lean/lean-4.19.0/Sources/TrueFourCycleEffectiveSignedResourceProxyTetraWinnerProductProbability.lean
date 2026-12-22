module

public import TrueFourCycleEffectiveSignedResourceProxyTetraWinnerWindowIntegral
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
noncomputable section

def effectiveTetraWinnerSet : Set ((ℝ×ℝ×ℝ)×EffectiveTetraOtherLives) :=
  {z | z.2∈effectiveTetraLiteralWinner z.1.1 z.1.2.1 z.1.2.2}

theorem effective_tetra_winner_measurable :
    MeasurableSet effectiveTetraWinnerSet := by
  unfold effectiveTetraWinnerSet effectiveTetraLiteralWinner
  simp only [mem_ofPred_eq]
  let F := (ℝ×ℝ×ℝ)×EffectiveTetraOtherLives
  have hlt (f g : F→ℝ) (hf : Measurable f) (hg : Measurable g) :
      MeasurableSet {p | f p<g p} := measurableSet_lt hf hg
  have h0 := hlt (fun p=>p.1.1) (fun p=>p.2.1.1) (by fun_prop) (by fun_prop)
  have h1 := hlt (fun p=>p.1.1) (fun p=>p.2.1.2) (by fun_prop) (by fun_prop)
  have h2 := hlt (fun p=>p.1.2.1) (fun p=>p.1.1) (by fun_prop) (by fun_prop)
  have h3 := hlt (fun p=>p.1.2.1) (fun p=>p.2.2.1) (by fun_prop) (by fun_prop)
  have h4 := hlt (fun p=>p.1.2.1) (fun p=>p.2.2.2.2) (by fun_prop) (by fun_prop)
  have h5 := hlt (fun p=>p.1.2.1) (fun p=>p.2.1.2) (by fun_prop) (by fun_prop)
  have h6 := hlt (fun p=>p.1.2.2) (fun p=>p.1.1) (by fun_prop) (by fun_prop)
  have h7 := hlt (fun p=>p.1.2.2) (fun p=>p.2.2.2.1) (by fun_prop) (by fun_prop)
  have h8 := hlt (fun p=>p.1.2.2) (fun p=>p.2.2.2.2) (by fun_prop) (by fun_prop)
  have h9 := hlt (fun p=>p.1.2.2) (fun p=>p.2.1.1) (by fun_prop) (by fun_prop)
  exact h0.inter (h1.inter ((h2.inter (h3.inter (h4.inter h5))).compl.inter
    ((h6.inter (h7.inter (h8.inter h9))).compl)))

theorem effective_tetra_literal_winner_product_probability
    (P₁ P₂ S T P₀ : Measure ℝ)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure S]
    [IsProbabilityMeasure T] [IsProbabilityMeasure P₀]
    (P R W : ℝ→ℝ) (hP : Continuous P) (hR : Continuous R) (hW : Continuous W)
    (hP₀ : EqOn P (offLifetimeTail P₀) (Icc 0 1))
    (hS : EqOn R (offLifetimeTail S) (Icc 0 1))
    (hT : EqOn W (offLifetimeTail T) (Icc 0 1))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let ν := volume.restrict (Ioc (0:ℝ) 1)
    let Λ := (volume.restrict (Ioc (0:ℝ) t)).prod (ν.prod ν)
    let μ := (P₁.prod P₂).prod (S.prod (T.prod P₀))
    ((Λ.prod μ).real effectiveTetraWinnerSet) =
    ∫ x in (0:ℝ)..t,(offLifetimeTail P₁ x*offLifetimeTail P₂ x)*
      (1-effectiveProxyTetraRival1 P R x-
        effectiveProxyTetraRival1 P W x+
        effectiveProxyTetraRival2 P R W x) := by
  intro ν Λ μ
  have hEvent := effective_tetra_winner_measurable
  let f := fun b : ℝ×ℝ×ℝ => μ.real (Prod.mk b ⁻¹' effectiveTetraWinnerSet)
  have hF : Measurable f := (measurable_measure_prodMk_left hEvent).ennreal_toReal
  have hB : ∀ b, ‖f b‖≤1 := by
    intro b
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f b from measureReal_nonneg)]
    have h1 : μ (Prod.mk b ⁻¹' effectiveTetraWinnerSet)≤1 :=
      (measure_mono (subset_univ _)).trans_eq (by simp)
    exact (ENNReal.toReal_mono (by simp) h1).trans_eq ENNReal.toReal_one
  have hI : Integrable f Λ := (integrable_const (μ:=Λ) (1:ℝ)).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall hB)
  change (((Λ.prod μ) effectiveTetraWinnerSet).toReal) = _
  rw [Measure.prod_apply hEvent,←integral_toReal (measurable_measure_prodMk_left hEvent).aemeasurable
    (Filter.Eventually.of_forall (fun _=>measure_lt_top _ _))]
  change ∫ p,f p ∂Λ = _
  rw [integral_prod _ hI]
  have hν (x : ℝ) : Integrable (fun p : ℝ×ℝ=>f (x,p)) (ν.prod ν) :=
    (integrable_const (μ:=ν.prod ν) (1:ℝ)).mono' (hF.comp ((measurable_const (a:=x)).prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p=>hB (x,p)))
  simp_rw [fun x=>integral_prod _ (hν x),ν,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    ←intervalIntegral.integral_of_le ht.1]
  exact effective_tetra_literal_winner_window_integral P₁ P₂ S T P₀ P R W hP hR hW hP₀ hS hT ht

#print axioms effective_tetra_literal_winner_product_probability
end
end JSP960.TrueFourCycle

