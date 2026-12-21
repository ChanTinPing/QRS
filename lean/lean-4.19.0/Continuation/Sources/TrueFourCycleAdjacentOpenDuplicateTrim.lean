module

-- Source-only: relative law replacement on each *independent* probe tape.
public import TrueFourCycleAdjacentOpenJointProbeTransfer
public import TrueFourCycleEffectiveProbeMarginals
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Filter Finset Set JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

private theorem adjacent_open_one_probe_relative {L : ℕ}
    (μ ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)]
    {ε : ℝ} (hε : 0≤ε) (guard : (Fin L→ℝ)→Prop) [DecidablePred guard]
    (d : (Fin L→ℝ)→EffectivePathLifeKey L→Option ℝ)
    (hRel : ∀ i a,a∈Icc (0:ℝ) 1→
      |offLifetimeTail (μ i) a-offLifetimeTail (ν i) a|≤ε*offLifetimeTail (ν i) a)
    (hU : ∀ x : Fin L→ℝ,(∀ i,x i∈Ioc (0:ℝ) 1) → guard x→
      ∀ i a,d x i=some a→a∈Icc (0:ℝ) 1)
    (hA : MeasurableSet {z : EffectiveProbeTape L | guard z.1 ∧
      ∀ i,z.2 i∈effectiveDeadlineSet (d z.1 i)}) :
    let P := Measure.pi (fun _ : Fin L=>clockMeasure)
    let A := {z : EffectiveProbeTape L | guard z.1 ∧ ∀ i,z.2 i∈effectiveDeadlineSet (d z.1 i)}
    |((P.prod (Measure.pi μ)) A).toReal-((P.prod (Measure.pi ν)) A).toReal|≤
      ((1+ε)^Fintype.card (EffectivePathLifeKey L)-1)*((P.prod (Measure.pi ν)) A).toReal := by
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  intro P A
  let e : (Fin L→ℝ)→EffectivePathLifeKey L→Option ℝ := fun _ _=>none
  have hAE : MeasurableSet {z : EffectiveProbeTape L | guard z.1 ∧
      ∀ i,z.2 i∈effectiveDeadlineSet (d z.1 i) ∧ z.2 i∈effectiveDeadlineSet (e z.1 i)} := by
    simpa only [e,effectiveDeadlineSet,Set.mem_univ,and_true] using hA
  have hEq : A = {z : EffectiveProbeTape L | guard z.1 ∧
      ∀ i,z.2 i∈effectiveDeadlineSet (d z.1 i) ∧ z.2 i∈effectiveDeadlineSet (e z.1 i)} := by
    ext z
    simp only [A,e,effectiveDeadlineSet,mem_setOf_eq,Set.mem_univ,and_true]
  have hX : ∀ᵐ x ∂P,∀ i,x i∈Ioc (0:ℝ) 1 := iid_clock_coordinates_unit
  have hD := hX.mono (fun x hx=>hU x hx)
  have hE : ∀ᵐ x ∂P,guard x→∀ i a,e x i=some a→a∈Icc (0:ℝ) 1 :=
    Eventually.of_forall fun _ _ _ _ hn=>Option.noConfusion hn
  rw [hEq,effective_marked_lifetime_rectangle_real P μ guard d e hAE,
    effective_marked_lifetime_rectangle_real P ν guard d e hAE]
  exact adjacent_effective_masked_joint_deadline_relative P μ ν hε guard d e hD hE hRel
    (adjacent_marked_lifetime_weight_integrable P μ guard d e hAE)
    (adjacent_marked_lifetime_weight_integrable P ν guard d e hAE)

theorem adjacent_open_left_probe_relative {L : ℕ}
    (μ ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)]
    (k : ℕ) {t ε : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (hε : 0≤ε)
    (hRel : ∀ i a,a∈Icc (0:ℝ) 1→
      |offLifetimeTail (μ i) a-offLifetimeTail (ν i) a|≤ε*offLifetimeTail (ν i) a) :
    let P := Measure.pi (fun _ : Fin L=>clockMeasure)
    let A := EffectiveLeftProbeEvent (L:=L) k t
    |((P.prod (Measure.pi μ)) A).toReal-((P.prod (Measure.pi ν)) A).toReal|≤
      ((1+ε)^Fintype.card (EffectivePathLifeKey L)-1)*((P.prod (Measure.pi ν)) A).toReal := by
  exact adjacent_open_one_probe_relative μ ν hε (fun x=>EffectiveOrderedMarkPrefix x k t)
    (fun x=>effectiveLeftDeadline x k t) hRel
    (fun _ hx hO i _ hd=>adjacent_left_deadline_unit hx ht hO i hd)
    (effective_left_probe_event_measurable k t)

theorem adjacent_open_right_probe_relative {L : ℕ}
    (μ ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)]
    (k : ℕ) {t ε : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (hε : 0≤ε)
    (hRel : ∀ i a,a∈Icc (0:ℝ) 1→
      |offLifetimeTail (μ i) a-offLifetimeTail (ν i) a|≤ε*offLifetimeTail (ν i) a) :
    let P := Measure.pi (fun _ : Fin L=>clockMeasure)
    let A := EffectiveRightProbeEvent (L:=L) k t
    |((P.prod (Measure.pi μ)) A).toReal-((P.prod (Measure.pi ν)) A).toReal|≤
      ((1+ε)^Fintype.card (EffectivePathLifeKey L)-1)*((P.prod (Measure.pi ν)) A).toReal := by
  exact adjacent_open_one_probe_relative μ ν hε
    (fun x=>EffectiveOrderedMarkPrefix (fun i=>x i.rev) k t)
    (fun x=>effectiveRightDeadline x k t) hRel
    (fun _ hx hO i _ hd=>adjacent_right_deadline_unit hx ht hO i hd)
    (effective_right_probe_event_measurable k t)

private theorem adjacent_independent_product_relative {A B a b c : ℝ}
    (hB : 0≤B) (ha : 0≤a) (_hb : 0≤b) (hc : 1≤c)
    (hA : |A-a|≤(c-1)*a) (hD : |B-b|≤(c-1)*b) :
    |A*B-a*b|≤(c^2-1)*(a*b) := by
  have hBB : B≤c*b := by linarith only [(abs_le.mp hD).2]
  have hδ : 0≤(c-1)*a := mul_nonneg (sub_nonneg.mpr hc) ha
  calc
    _=|(A-a)*B+a*(B-b)| := by ring_nf
    _≤|(A-a)*B|+|a*(B-b)| := abs_add_le _ _
    _≤((c-1)*a)*(c*b)+a*((c-1)*b) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hB,abs_of_nonneg ha]
      exact add_le_add ((mul_le_mul_of_nonneg_right hA hB).trans
        (mul_le_mul_of_nonneg_left hBB hδ)) (mul_le_mul_of_nonneg_left hD ha)
    _=_ := by ring

/-- Do not merge the mark clocks or the lifetime copies. The two
one-probe probabilities are multiplied, and both relative fees are
retained even when one of the common probabilities vanishes. -/
theorem adjacent_open_duplicate_probe_product_relative {L : ℕ}
    (μ ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)]
    (k l : ℕ) {t s ε : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (hs : s∈Set.Icc (0:ℝ) 1) (hε : 0≤ε)
    (hRel : ∀ i a,a∈Icc (0:ℝ) 1→
      |offLifetimeTail (μ i) a-offLifetimeTail (ν i) a|≤ε*offLifetimeTail (ν i) a) :
    let P := Measure.pi (fun _ : Fin L=>clockMeasure)
    let f ξ := ((P.prod (Measure.pi ξ)) (EffectiveLeftProbeEvent k t)).toReal
    let g ξ := ((P.prod (Measure.pi ξ)) (EffectiveRightProbeEvent l s)).toReal
    |f μ*g μ-f ν*g ν|≤
      (((1+ε)^Fintype.card (EffectivePathLifeKey L))^2-1)*(f ν*g ν) := by
  intro P f g
  apply adjacent_independent_product_relative ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg (one_le_pow₀ (by linarith only [hε]))
  · exact adjacent_open_left_probe_relative μ ν k ht hε hRel
  · exact adjacent_open_right_probe_relative μ ν l hs hε hRel

#print axioms adjacent_open_duplicate_probe_product_relative
end
end JSP960.TrueFourCycle
