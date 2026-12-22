module

public import TrueFourCycleEffectiveSignedResourceProxyPathOrdinaryStepDomination
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section

/-- The exact cut at a moving shared clock is a measurable parameter of
the ordinary finite arm, with no continuity imposed on a hard cutoff. -/
theorem effective_proxy_uniform_arm_param_measurable {k : ℕ}
    (w : Fin k→ℝ→ℝ) (hM : ∀ i,Measurable (w i)) (b : ℝ) :
    Measurable (fun a=>effectiveUniformArmMass w a b) := by
  let M := Measure.pi (fun _ : Fin k=>clockMeasure)
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let S : Set (ℝ×(Fin k→ℝ)) := {p|EffectiveOrderedMarkWindow p.2 k p.1 b}
  have hS : MeasurableSet S := by
    have H : S = Prod.snd ⁻¹' {x : Fin k→ℝ | EffectiveOrderedMarkPrefix x k b} ∩
      ⋂ i : Fin k,{p : ℝ×(Fin k→ℝ)|p.1<p.2 i} := by
      ext x
      simp only [S,mem_ofPred_eq,EffectiveOrderedMarkWindow,mem_inter_iff,Set.mem_preimage,mem_iInter]
      constructor
      · rintro ⟨H,H'⟩
        exact ⟨H,fun i=>H' i i.isLt⟩
      · rintro ⟨H,H'⟩
        exact ⟨H,fun i _=>H' i⟩
    rw [H]
    exact ((effective_ordered_prefix_measurable k b).preimage measurable_snd).inter
      (MeasurableSet.iInter fun i=>measurableSet_lt measurable_fst
        ((measurable_pi_apply i).comp measurable_snd))
  let F := fun p : ℝ×(Fin k→ℝ)=>if p∈S then ∏ i,w i (p.2 i) else 0
  have hF : Measurable F :=
    Measurable.ite hS (Finset.measurable_prod _ (fun i _=>
      (hM i).comp ((measurable_pi_apply i).comp measurable_snd))) measurable_const
  exact (hF.stronglyMeasurable.integral_prod_right' (ν:=M)).measurable

theorem effective_proxy_uniform_arm_unit {k : ℕ} (w : Fin k→ℝ→ℝ)
    (hM : ∀ i,Measurable (w i)) (hB : ∀ i t,0≤w i t ∧ w i t≤1) (a b : ℝ) :
    effectiveUniformArmMass w a b∈Icc (0:ℝ) 1 := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let M := Measure.pi (fun _ : Fin k=>clockMeasure)
  let F := fun p : Fin k→ℝ=>if EffectiveOrderedMarkWindow p k a b then ∏ i,w i (p i) else 0
  have hM' : Measurable F := Measurable.ite (effective_ordered_arm_window_measurable a b)
    (Finset.measurable_prod _ (fun i _=>(hM i).comp (measurable_pi_apply i))) measurable_const
  have hB' (x : Fin k→ℝ) : F x∈Icc (0:ℝ) 1 := by
    unfold F
    split
    · exact ⟨Finset.prod_nonneg fun i _=>(hB i _).1,
        Finset.prod_le_one₀ (fun i _=>(hB i _).1) (fun i _=>(hB i _).2)⟩
    · norm_num
  have hI : Integrable F M := (integrable_const (μ:=M) (1:ℝ)).mono' hM'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (hB' x).1];exact (hB' x).2)
  exact ⟨integral_nonneg (fun x=>(hB' x).1),
    (integral_mono hI (integrable_const (1:ℝ)) (fun x=>(hB' x).2)).trans_eq (by simp [M])⟩

#print axioms effective_proxy_uniform_arm_param_measurable
end
end JSP960.TrueFourCycle
