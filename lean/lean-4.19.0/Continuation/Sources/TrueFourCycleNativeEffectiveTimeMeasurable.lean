module

public import TrueFourCycleNativeShortConeCovariance
public import TrueFourCycleNativeTetraPackedComparison
@[expose] public section

/-! Time parameters vary measurably while all named-mark and port
laws remain fixed. This is distinct from pointwise measurability
of a probe in its tape at a fixed deadline. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

private theorem measurable_ordered_marks_param {X : Type*} [MeasurableSpace X]
    {L : ℕ} (m : X→Fin L→ℝ) (t : X→ℝ) (k : ℕ)
    (hm : ∀ i,Measurable (fun x=>m x i)) (ht : Measurable t) :
    MeasurableSet {x | EffectiveOrderedMarkPrefix (m x) k (t x)} := by
  unfold EffectiveOrderedMarkPrefix
  simp only [ofPred_and,ofPred_forall]
  apply MeasurableSet.inter
  · refine MeasurableSet.iInter (fun i=>?_ )
    by_cases hi : i.val<k
    · simpa only [hi,true_implies,Set.iInter_true] using measurableSet_lt (hm i) ht
    · simp [hi]
  · refine MeasurableSet.iInter (fun i=>MeasurableSet.iInter (fun j=>?_ ))
    by_cases hi : i.val<j.val <;> by_cases hj : j.val<k
    · simpa only [hi,hj,true_implies,Set.iInter_true] using measurableSet_lt (hm j) (hm i)
    all_goals simp [hi,hj]

private theorem measurable_left_life_param {X : Type*} [MeasurableSpace X]
    {L : ℕ} (m : X→Fin L→ℝ) (d : X→EffectivePathLifeKey L→ℝ) (t : X→ℝ) (k : ℕ)
    (hm : ∀ i,Measurable (fun x=>m x i)) (hd : ∀ i,Measurable (fun x=>d x i))
    (ht : Measurable t) (i : EffectivePathLifeKey L) :
    MeasurableSet {x | d x i∈effectiveDeadlineSet (effectiveLeftDeadline (m x) k (t x) i)} := by
  cases i with
  | inl i =>
    by_cases h0 : i.val=0
    · simpa only [effectiveLeftDeadline,dite_eq_left h0,effectiveDeadlineSet,Set.mem_Ioi] using
        measurableSet_lt ht (hd (.inl i))
    · by_cases hi : i.val≤k
      · simp only [effectiveLeftDeadline,dite_eq_right h0,ite_eq_left hi,effectiveDeadlineSet,Set.mem_Ioi]
        exact measurableSet_lt (hm _) (hd (.inl i))
      · simp [effectiveLeftDeadline,h0,hi,effectiveDeadlineSet]
  | inr i =>
    by_cases hi : i.val<k
    · simpa only [effectiveLeftDeadline,ite_eq_left hi,effectiveDeadlineSet,Set.mem_Ioi] using
        measurableSet_lt (hm i) (hd (.inr i))
    · simp [effectiveLeftDeadline,hi,effectiveDeadlineSet]

private theorem measurable_left_probe_param {X : Type*} [MeasurableSpace X] {L : ℕ}
    (k : ℕ) (t : X→ℝ) (ht : Measurable t) :
    MeasurableSet {z : X×EffectiveProbeTape L | z.2∈EffectiveLeftProbeEvent k (t z.1)} := by
  let m (z : X×EffectiveProbeTape L) := z.2.1
  let d (z : X×EffectiveProbeTape L) := z.2.2
  have hm (i : Fin L) : Measurable (fun z=>m z i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hd (i : EffectivePathLifeKey L) : Measurable (fun z=>d z i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  change MeasurableSet {z : X×EffectiveProbeTape L |
    EffectiveOrderedMarkPrefix (m z) k (t z.1) ∧
    ∀ i,d z i∈effectiveDeadlineSet (effectiveLeftDeadline (m z) k (t z.1) i)}
  rw [ofPred_and,ofPred_forall]
  exact (measurable_ordered_marks_param m (t∘Prod.fst) k hm (ht.comp measurable_fst)).inter
    (MeasurableSet.iInter
      (measurable_left_life_param m d (t∘Prod.fst) k hm hd (ht.comp measurable_fst)))

private theorem measurable_right_probe_param {X : Type*} [MeasurableSpace X] {L : ℕ}
    (l : ℕ) (s : X→ℝ) (hs : Measurable s) :
    MeasurableSet {z : X×EffectiveProbeTape L | z.2∈EffectiveRightProbeEvent l (s z.1)} := by
  let m (z : X×EffectiveProbeTape L) (j : Fin L) := z.2.1 j.rev
  let d (z : X×EffectiveProbeTape L) (j : EffectivePathLifeKey L) := z.2.2 (effectivePathLifeRev j)
  have hm (j : Fin L) : Measurable (fun z=>m z j) :=
    (measurable_pi_apply j.rev).comp (measurable_fst.comp measurable_snd)
  have hd (j : EffectivePathLifeKey L) : Measurable (fun z=>d z j) :=
    (measurable_pi_apply (effectivePathLifeRev j)).comp (measurable_snd.comp measurable_snd)
  change MeasurableSet {z : X×EffectiveProbeTape L |
    EffectiveOrderedMarkPrefix (m z) l (s z.1) ∧
    ∀ i,z.2.2 i∈effectiveDeadlineSet (effectiveRightDeadline z.2.1 l (s z.1) i)}
  rw [ofPred_and,ofPred_forall]
  exact (measurable_ordered_marks_param m (s∘Prod.fst) l hm (hs.comp measurable_fst)).inter
    (MeasurableSet.iInter (fun i=>by
      simpa only [m,d,effectiveRightDeadline,effective_path_life_rev_rev,Function.comp_apply] using
        measurable_left_life_param m d (s∘Prod.fst) l hm hd
          (hs.comp measurable_fst) (effectivePathLifeRev i)))

theorem effective_passive_cone_measurable_horizons {X : Type*} [MeasurableSpace X] {L : ℕ}
    (μ : Fin L→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (t s u : X→ℝ) (ht : Measurable t) (hs : Measurable s) (hu : Measurable u) :
    Measurable (fun x=>effectivePassiveConeMoment μ ν ρ (t x) (s x) (u x)) := by
  let P : Measure (EffectiveProbeTape L) := (Measure.pi μ).prod (Measure.pi ν)
  have hL (k : ℕ) : Measurable (fun x=>(P (EffectiveLeftProbeEvent k (t x))).toReal) :=
    (measurable_measure_prodMk_left (ν:=P) (measurable_left_probe_param k t ht)).ennreal_toReal
  have hR (l : ℕ) : Measurable (fun x=>(P (EffectiveRightProbeEvent l (s x))).toReal) :=
    (measurable_measure_prodMk_left (ν:=P) (measurable_right_probe_param l s hs)).ennreal_toReal
  have hJ (k l : ℕ) : Measurable (fun x=>(P (EffectiveJointProbeEvent k l (t x) (s x))).toReal) := by
    have hEvent :
      {z : X×EffectiveProbeTape L | z.2∈EffectiveJointProbeEvent k l (t z.1) (s z.1)} =
        {z | z.2∈EffectiveLeftProbeEvent k (t z.1)}∩
        {z | z.2∈EffectiveRightProbeEvent l (s z.1)} := by
      ext z
      simp only [EffectiveJointProbeEvent,EffectiveLeftProbeEvent,EffectiveRightProbeEvent,
        mem_inter_iff,mem_ofPred_eq,forall_and]
      tauto
    have hM : MeasurableSet {z : X×EffectiveProbeTape L |
        z.2∈EffectiveJointProbeEvent k l (t z.1) (s z.1)} := by
      rw [hEvent]
      exact (measurable_left_probe_param k t ht).inter (measurable_right_probe_param l s hs)
    exact (measurable_measure_prodMk_left (ν:=P) hM).ennreal_toReal
  have hU : Measurable (fun x=>∫ y,pathBoolWeight (decide (u x<y)) ∂ρ) := by
    have hSet : MeasurableSet {z : X×ℝ | u z.1<z.2} :=
      measurableSet_lt (hu.comp measurable_fst) measurable_snd
    have hPoint (x : X) :
        (∫ y,pathBoolWeight (decide (u x<y)) ∂ρ)=(ρ (Ioi (u x))).toReal := by
      have hF : (fun y=>pathBoolWeight (decide (u x<y)))=(Ioi (u x)).indicator (fun _=>(1:ℝ)) := by
        funext y
        by_cases hh : u x<y <;> simp [pathBoolWeight,Set.indicator,hh]
      rw [hF,integral_indicator measurableSet_Ioi,integral_const]
      simp [Measure.real]
    simp_rw [hPoint]
    exact (measurable_measure_prodMk_left (ν:=ρ) hSet).ennreal_toReal
  unfold effectivePassiveConeMoment
  exact hU.mul (Finset.measurable_sum _ (fun k _=>Finset.measurable_sum _ (fun l _=>
    measurable_const.mul ((hJ k.val l.val).sub ((hL k.val).mul (hR l.val))))))

end
end JSP960.TrueFourCycle
