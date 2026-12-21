module

public import TrueFourCycleEffectiveMixedPositiveDuplicateMiddle
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_duplicate_ordered_integrable_continuous (k : ℕ) (U V : ℝ)
    (f : ((Fin k→ℝ)×(Fin k→ℝ))→ℝ) (hf : Continuous f) :
    Integrable f ((effectiveOrderedPhaseMeasure k U).prod (effectiveOrderedPhaseMeasure k V)) := by
  let B := (Set.pi Set.univ (fun _ : Fin k=>Icc (0:ℝ) U)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin k=>Icc (0:ℝ) V))
  let μ := (effectiveOrderedPhaseMeasure k U).prod (effectiveOrderedPhaseMeasure k V)
  have hK : IsCompact B := (isCompact_univ_pi fun _=>isCompact_Icc).prod
    (isCompact_univ_pi fun _=>isCompact_Icc)
  have hB : ∀ᵐ z ∂μ,z∈B := by
    unfold μ effectiveOrderedPhaseMeasure
    rw [Measure.prod_restrict]
    have hmU : MeasurableSet {x : Fin k→ℝ | EffectiveOrderedMarkWindow x k 0 U} :=
      effective_ordered_arm_window_measurable 0 U
    have hmV : MeasurableSet {x : Fin k→ℝ | EffectiveOrderedMarkWindow x k 0 V} :=
      effective_ordered_arm_window_measurable 0 V
    filter_upwards [ae_restrict_mem (hmU.prod hmV)] with z hz
    change (∀ i ∈ (Set.univ : Set (Fin k)),z.1 i ∈ Icc 0 U) ∧
      ∀ j ∈ (Set.univ : Set (Fin k)),z.2 j ∈ Icc 0 V
    exact ⟨fun i _=>⟨(hz.1.2 i i.isLt).le,(hz.1.1.1 i i.isLt).le⟩,
      fun j _=>⟨(hz.2.2 j j.isLt).le,(hz.2.1.1 j j.isLt).le⟩⟩
  have hI : Integrable f (μ.restrict B) := hf.continuousOn.integrableOn_compact hK
  rwa [Measure.restrict_eq_self_of_ae_mem hB] at hI

theorem effective_duplicate_path_product_continuous
    (A W : ℝ→Matrix I I ℝ) (hA : Continuous A) (hW : Continuous W)
    (k : ℕ) : Continuous (fun z : (Fin k→ℝ)×(Fin k→ℝ) =>
      effectiveDuplicatePathProduct A W k z.1 z.2) := by
  induction k with
  | zero =>
    change Continuous (fun _ : (Fin 0→ℝ)×(Fin 0→ℝ) => (1:Matrix I I ℝ))
    exact continuous_const
  | succ k ih =>
    have hC : Continuous (fun z : (Fin (k+1)→ℝ)×(Fin (k+1)→ℝ)=>
        effectiveDuplicateKernel (A (z.1 0)) (W (z.2 0))) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact (((continuous_apply j).comp ((continuous_apply i).comp (hA.comp
        ((continuous_apply 0).comp continuous_fst))))).mul
          ((continuous_apply i).comp ((continuous_apply j).comp (hW.comp
            ((continuous_apply 0).comp continuous_snd))))
    have hTail : Continuous (fun z : (Fin (k+1)→ℝ)×(Fin (k+1)→ℝ)=>
        ((fun i : Fin k=>z.1 i.succ),(fun i : Fin k=>z.2 i.succ))) :=
      (continuous_pi fun i=>(continuous_apply i.succ).comp continuous_fst).prodMk
        (continuous_pi fun i=>(continuous_apply i.succ).comp continuous_snd)
    exact hC.mul (ih.comp hTail)

#print axioms effective_duplicate_path_product_continuous
#print axioms effective_duplicate_ordered_integrable_continuous
end
end JSP960.TrueFourCycle

