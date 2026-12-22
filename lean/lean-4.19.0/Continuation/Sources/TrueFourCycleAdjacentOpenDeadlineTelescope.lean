module

-- Source-only: products of all queried clipped port tails, with repeats as occurrences.
public import TrueFourCycleEffectiveRelativePortProductCentre
public import TrueFourCycleEffectiveDeadlineRectangle
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators Classical
noncomputable section

theorem adjacent_effective_optional_deadline_relative
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0≤ε) (d : Option ℝ)
    (hd : ∀ t,d=some t→t∈Set.Icc (0:ℝ) 1)
    (hRel : ∀ t∈Set.Icc (0:ℝ) 1, |offLifetimeTail μ t-offLifetimeTail ν t|≤ε*offLifetimeTail ν t) :
    |effectiveDeadlineTail μ d-effectiveDeadlineTail ν d|≤ε*effectiveDeadlineTail ν d := by
  cases d with
  | none => simpa [effectiveDeadlineTail,effectiveDeadlineSet] using hε
  | some t => exact hRel t (hd t rfl)

theorem adjacent_effective_deadline_prob_relative {I : Type*} [Fintype I]
    (μ ν : I→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)]
    {ε : ℝ} (hε : 0≤ε) (d : I→Option ℝ)
    (hd : ∀ i t,d i=some t→t∈Set.Icc (0:ℝ) 1)
    (hRel : ∀ i t,t∈Set.Icc (0:ℝ) 1 →
      |offLifetimeTail (μ i) t-offLifetimeTail (ν i) t|≤ε*offLifetimeTail (ν i) t) :
    |(∏ i,effectiveDeadlineTail (μ i) (d i))-(∏ i,effectiveDeadlineTail (ν i) (d i))|≤
      ((1+ε)^Fintype.card I-1)*(∏ i,effectiveDeadlineTail (ν i) (d i)) := by
  have h := effective_positive_word_relative_perturbation (Finset.univ : Finset I)
    (fun i=>effectiveDeadlineTail (μ i) (d i)) (fun i=>effectiveDeadlineTail (ν i) (d i)) hε
    (fun i _=>ENNReal.toReal_nonneg) (fun i _=>ENNReal.toReal_nonneg)
    (fun i _=>adjacent_effective_optional_deadline_relative hε (d i) (hd i) (hRel i))
  simpa only [Finset.card_univ] using h

theorem adjacent_effective_deadline_merge_unit (d e : Option ℝ)
    (hd : ∀ t,d=some t→t∈Set.Icc (0:ℝ) 1) (he : ∀ t,e=some t→t∈Set.Icc (0:ℝ) 1) :
    ∀ t,effectiveDeadlineMerge d e=some t→t∈Set.Icc (0:ℝ) 1 := by
  intro t ht
  cases hD : d <;> cases hE : e
  · simp [hD,hE,effectiveDeadlineMerge] at ht
  · exact he t (by simpa only [hD,effectiveDeadlineMerge] using ht)
  · exact hd t (by simpa only [hD,hE,effectiveDeadlineMerge] using ht)
  · rename_i x y
    have h : max x y=t := by simpa only [hD,hE,effectiveDeadlineMerge,Option.some.injEq] using ht
    rw [←h]
    have hx := hd x hD
    have hy := he y hE
    exact ⟨hx.1.trans (le_max_left _ _),max_le hx.2 hy.2⟩

/-- This is the relative comparison for one joint ordered probe integrand.
Independent products apply the same statement on the tagged disjoint sum
of their physical occurrence coordinates, not on their union of labels. -/
theorem adjacent_effective_masked_joint_deadline_relative {I X : Type*} [Fintype I]
    [MeasurableSpace X] (P : Measure X)
    (μ ν : I→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)]
    {ε : ℝ} (hε : 0≤ε) (guard : X→Prop) [DecidablePred guard]
    (d e : X→I→Option ℝ)
    (hd : ∀ᵐ x ∂P,guard x→∀ i t,d x i=some t→t∈Set.Icc (0:ℝ) 1)
    (he : ∀ᵐ x ∂P,guard x→∀ i t,e x i=some t→t∈Set.Icc (0:ℝ) 1)
    (hRel : ∀ i t,t∈Set.Icc (0:ℝ) 1 →
      |offLifetimeTail (μ i) t-offLifetimeTail (ν i) t|≤ε*offLifetimeTail (ν i) t)
    (hμ : Integrable (fun x=>if guard x then
      ∏ i,effectiveDeadlineTail (μ i) (effectiveDeadlineMerge (d x i) (e x i)) else 0) P)
    (hν : Integrable (fun x=>if guard x then
      ∏ i,effectiveDeadlineTail (ν i) (effectiveDeadlineMerge (d x i) (e x i)) else 0) P) :
    |(∫ x,if guard x then
      ∏ i,effectiveDeadlineTail (μ i) (effectiveDeadlineMerge (d x i) (e x i)) else 0 ∂P)-
     (∫ x,if guard x then
      ∏ i,effectiveDeadlineTail (ν i) (effectiveDeadlineMerge (d x i) (e x i)) else 0 ∂P)|≤
      ((1+ε)^Fintype.card I-1)*(∫ x,if guard x then
      ∏ i,effectiveDeadlineTail (ν i) (effectiveDeadlineMerge (d x i) (e x i)) else 0 ∂P) := by
  let f (x : X) := if guard x then
    ∏ i,effectiveDeadlineTail (μ i) (effectiveDeadlineMerge (d x i) (e x i)) else 0
  let g (x : X) := if guard x then
    ∏ i,effectiveDeadlineTail (ν i) (effectiveDeadlineMerge (d x i) (e x i)) else 0
  let C := (1+ε)^Fintype.card I-1
  have hD : ∀ᵐ x ∂P,|f x-g x|≤C*g x := by
    filter_upwards [hd,he] with x hx hy
    by_cases hG : guard x
    · simp only [f,g,ite_eq_left hG]
      exact adjacent_effective_deadline_prob_relative μ ν hε
        (fun i=>effectiveDeadlineMerge (d x i) (e x i))
        (fun i=>adjacent_effective_deadline_merge_unit (d x i) (e x i) (hx hG i) (hy hG i))
        hRel
    · simp [f,g,hG]
  change |(∫ x,f x ∂P)-(∫ x,g x ∂P)|≤C*(∫ x,g x ∂P)
  rw [←integral_sub hμ hν]
  calc
    _≤∫ x,|f x-g x| ∂P := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=P) (fun x=>f x-g x))
    _≤∫ x,C*g x ∂P := integral_mono_ae (hμ.sub hν).abs (hν.const_mul C) hD
    _=_ := integral_const_mul _ _

#print axioms adjacent_effective_masked_joint_deadline_relative
end
end JSP960.TrueFourCycle
