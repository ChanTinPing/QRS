module

-- Source-only: physical a.e. deadlines and relative probability of a literal ordered probe.
public import TrueFourCycleAdjacentOpenDeadlineTelescope
public import TrueFourCycleEffectiveSignedResourceProxyPathTailProbes
public import BookPrivateCavityUnitSupport
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Filter Finset Set JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

theorem adjacent_left_deadline_unit {L k : ℕ} {x : Fin L→ℝ} {t : ℝ}
    (hX : ∀ i,x i∈Ioc (0:ℝ) 1) (ht : t∈Set.Icc (0:ℝ) 1)
    (hO : EffectiveOrderedMarkPrefix x k t)
    (i : EffectivePathLifeKey L) {s : ℝ}
    (hS : effectiveLeftDeadline x k t i=some s) : s∈Set.Icc (0:ℝ) 1 := by
  refine ⟨?_,effective_proxy_left_deadline_below_one ht.2 hO i hS⟩
  cases i with
  | inl j =>
      simp only [effectiveLeftDeadline] at hS
      split at hS
      · injection hS with h
        exact h ▸ ht.1
      · split at hS
        · injection hS with h
          exact h ▸ (hX ⟨j.val-1,by omega⟩).1.le
        · cases hS
  | inr j =>
      simp only [effectiveLeftDeadline] at hS
      split at hS
      · injection hS with h
        exact h ▸ (hX j).1.le
      · cases hS

theorem adjacent_right_deadline_unit {L k : ℕ} {x : Fin L→ℝ} {t : ℝ}
    (hX : ∀ i,x i∈Ioc (0:ℝ) 1) (ht : t∈Set.Icc (0:ℝ) 1)
    (hO : EffectiveOrderedMarkPrefix (fun j=>x j.rev) k t)
    (i : EffectivePathLifeKey L) {s : ℝ}
    (hS : effectiveRightDeadline x k t i=some s) : s∈Set.Icc (0:ℝ) 1 :=
  adjacent_left_deadline_unit (fun i=>hX i.rev) ht hO (effectivePathLifeRev i) hS

/-- Conditional probability of a real marked rectangle is bounded by one;
its integrability follows directly from the measurable event and is not
an extra assumption about the tail law. -/
theorem adjacent_marked_lifetime_weight_integrable {I X : Type*} [Fintype I] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (ν : I→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (guard : X→Prop) [DecidablePred guard] (d e : X→I→Option ℝ)
    (hSet : MeasurableSet {z : X×(I→ℝ) | guard z.1 ∧
      ∀ i,z.2 i∈effectiveDeadlineSet (d z.1 i) ∧ z.2 i∈effectiveDeadlineSet (e z.1 i)}) :
    Integrable (fun x=>if guard x then
      ∏ i,effectiveDeadlineTail (ν i) (effectiveDeadlineMerge (d x i) (e x i)) else 0) P := by
  let A := {z : X×(I→ℝ) | guard z.1 ∧
      ∀ i,z.2 i∈effectiveDeadlineSet (d z.1 i) ∧ z.2 i∈effectiveDeadlineSet (e z.1 i)}
  have hMeas : Measurable (fun x=>(Measure.pi ν) (Prod.mk x ⁻¹' A)) :=
    measurable_measure_prodMk_left hSet
  have hRead (x : X) :
      (if guard x then ∏ i,effectiveDeadlineTail (ν i) (effectiveDeadlineMerge (d x i) (e x i))
        else 0) = ((Measure.pi ν) (Prod.mk x ⁻¹' A)).toReal := by
    by_cases hX : guard x
    · simp only [ite_eq_left hX]
      symm
      simpa only [A,preimage_ofPred_eq,hX,true_and] using
        (effectiveDeadline_pi_mass ν (d x) (e x))
    · simp [A,hX]
  simp_rw [hRead]
  refine (integrable_const (1:ℝ)).mono' hMeas.ennreal_toReal.aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,←ENNReal.toReal_one]
  exact ENNReal.toReal_mono (by simp) MeasureTheory.prob_le_one

theorem adjacent_open_joint_probe_relative {L : ℕ}
    (μ ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)]
    (k l : ℕ) {s t ε : ℝ} (hs : s∈Set.Icc (0:ℝ) 1) (ht : t∈Set.Icc (0:ℝ) 1) (hε : 0≤ε)
    (hRel : ∀ i a,a∈Set.Icc (0:ℝ) 1 →
      |offLifetimeTail (μ i) a-offLifetimeTail (ν i) a|≤ε*offLifetimeTail (ν i) a) :
    let P := Measure.pi (fun _ : Fin L=>clockMeasure)
    let A := EffectiveJointProbeEvent (L:=L) k l t s
    |((P.prod (Measure.pi μ)) A).toReal-((P.prod (Measure.pi ν)) A).toReal|≤
      ((1+ε)^Fintype.card (EffectivePathLifeKey L)-1)*((P.prod (Measure.pi ν)) A).toReal := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  intro P A
  let guard (x : Fin L→ℝ) :=
    EffectiveOrderedMarkPrefix x k t ∧ EffectiveOrderedMarkPrefix (fun i=>x i.rev) l s
  let d (x : Fin L→ℝ) := effectiveLeftDeadline x k t
  let e (x : Fin L→ℝ) := effectiveRightDeadline x l s
  have hA : MeasurableSet {z : EffectiveProbeTape L | guard z.1 ∧
      ∀ i,z.2 i∈effectiveDeadlineSet (d z.1 i) ∧ z.2 i∈effectiveDeadlineSet (e z.1 i)} :=
    effective_joint_probe_event_measurable k l t s
  have hX : ∀ᵐ x ∂P,∀ i,x i∈Ioc (0:ℝ) 1 := iid_clock_coordinates_unit
  have hD : ∀ᵐ x ∂P,guard x→∀ i a,d x i=some a→a∈Set.Icc (0:ℝ) 1 :=
    hX.mono (fun x hM hG i _ hJ=>adjacent_left_deadline_unit hM ht hG.1 i hJ)
  have hE : ∀ᵐ x ∂P,guard x→∀ i a,e x i=some a→a∈Set.Icc (0:ℝ) 1 :=
    hX.mono (fun x hM hG i _ hJ=>adjacent_right_deadline_unit hM hs hG.2 i hJ)
  rw [show A={z : EffectiveProbeTape L | guard z.1 ∧
      ∀ i,z.2 i∈effectiveDeadlineSet (d z.1 i) ∧ z.2 i∈effectiveDeadlineSet (e z.1 i)} from rfl]
  rw [effective_marked_lifetime_rectangle_real P μ guard d e hA,
    effective_marked_lifetime_rectangle_real P ν guard d e hA]
  exact adjacent_effective_masked_joint_deadline_relative P μ ν hε guard d e hD hE hRel
    (adjacent_marked_lifetime_weight_integrable P μ guard d e hA)
    (adjacent_marked_lifetime_weight_integrable P ν guard d e hA)

#print axioms adjacent_open_joint_probe_relative
end
end JSP960.TrueFourCycle
