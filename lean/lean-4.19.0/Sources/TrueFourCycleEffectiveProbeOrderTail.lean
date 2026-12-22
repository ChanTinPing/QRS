module

public import TrueFourCycleEffectiveNamedOrderTail
public import TrueFourCycleEffectiveProbeMarginals
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem effective_ordered_mark_prefix_mono {L d k : ℕ} (h : d≤k)
    {m : Fin L→ℝ} {t : ℝ} (hm : EffectiveOrderedMarkPrefix m k t) :
    EffectiveOrderedMarkPrefix m d t :=
  ⟨fun j hj=>hm.1 j (hj.trans_le h),fun i j hij hj=>hm.2 i j hij (hj.trans_le h)⟩

theorem effective_reflected_named_prefix_factorial_bound {L d : ℕ} (hd : d≤L)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] (t : ℝ) :
    (PriorityClockLaw.clockMeasure ν) {m : Fin L→ℝ | EffectiveOrderedMarkPrefix (fun i=>m i.rev) d t}
      ≤ (d.factorial:ℝ≥0∞)⁻¹ := by
  let r : Fin L ≃ Fin L := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  have H := PriorityClockLaw.exchangeable ν r
  have hEq : (⇑(MeasurableEquiv.piCongrLeft (fun _=>ℝ) r))=(fun x=>x ∘ r) := by
    funext x i
    calc
      _ = MeasurableEquiv.piCongrLeft (fun _=>ℝ) r x (r (r.symm i)) := by rw [r.apply_symm_apply]
      _ = x (r.symm i) := by rw [MeasurableEquiv.piCongrLeft_apply_apply]
      _ = x (r i) := rfl
  rw [hEq] at H
  have hM : MeasurableSet {m : Fin L→ℝ | EffectiveOrderedMarkPrefix m d t} :=
    effective_ordered_prefix_measurable d t
  change (PriorityClockLaw.clockMeasure ν) ((fun x : Fin L→ℝ=>x ∘ r) ⁻¹'
    {m : Fin L→ℝ | EffectiveOrderedMarkPrefix m d t})≤_
  rw [←Measure.map_apply H.measurable hM,H.map_eq]
  exact effective_named_prefix_factorial_bound hd ν t

theorem effective_left_probe_factorial_bound {L d k : ℕ} (hd : d≤L) (hdk : d≤k)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] (t : ℝ) :
    ((PriorityClockLaw.clockMeasure μ).prod (Measure.pi ν)) (EffectiveLeftProbeEvent k t) ≤
      (d.factorial:ℝ≥0∞)⁻¹ := by
  let S := {m : Fin L→ℝ | EffectiveOrderedMarkPrefix m d t}
  have hM : MeasurableSet S := effective_ordered_prefix_measurable d t
  have hSub : EffectiveLeftProbeEvent k t⊆Prod.fst ⁻¹' S :=
    fun _ hz=>effective_ordered_mark_prefix_mono hdk hz.1
  calc
    _ ≤ ((PriorityClockLaw.clockMeasure μ).prod (Measure.pi ν)) (Prod.fst ⁻¹' S) := measure_mono hSub
    _ = (PriorityClockLaw.clockMeasure μ) S := by
      rw [←Measure.map_apply measurable_fst hM,Measure.map_fst_prod,measure_univ,one_smul]
    _ ≤ _ := effective_named_prefix_factorial_bound hd μ t

theorem effective_right_probe_factorial_bound {L d k : ℕ} (hd : d≤L) (hdk : d≤k)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] (t : ℝ) :
    ((PriorityClockLaw.clockMeasure μ).prod (Measure.pi ν)) (EffectiveRightProbeEvent k t) ≤
      (d.factorial:ℝ≥0∞)⁻¹ := by
  let S := {m : Fin L→ℝ | EffectiveOrderedMarkPrefix (fun i=>m i.rev) d t}
  have hM : MeasurableSet S := effective_ordered_reflected_prefix_measurable d t
  have hSub : EffectiveRightProbeEvent k t⊆Prod.fst ⁻¹' S :=
    fun _ hz=>effective_ordered_mark_prefix_mono hdk hz.1
  calc
    _ ≤ ((PriorityClockLaw.clockMeasure μ).prod (Measure.pi ν)) (Prod.fst ⁻¹' S) := measure_mono hSub
    _ = (PriorityClockLaw.clockMeasure μ) S := by
      rw [←Measure.map_apply measurable_fst hM,Measure.map_fst_prod,measure_univ,one_smul]
    _ ≤ _ := effective_reflected_named_prefix_factorial_bound hd μ t

#print axioms effective_left_probe_factorial_bound
#print axioms effective_right_probe_factorial_bound
end
end JSP960.TrueFourCycle
