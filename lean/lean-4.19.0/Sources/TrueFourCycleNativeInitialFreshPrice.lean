module

public import TrueFourCycleNativeNamedSingletonEnvelope
@[expose] public section

/-! Immediate extra adjacency in a preplanted support is a host
event only. All retained marked clock coordinates then belong
to the fresh bank. This prices a fixed initial-excess chart with
one clock factorial and no genuine old-history likelihood. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {R I Q : Type*} [Fintype R] [Fintype I] [Fintype Q]
variable {g : Graph} {os : List Offer} {B : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance (a : Address R g os B) : DecidablePred (fun q=>q∈Cone a) := Classical.decPred _

set_option maxHeartbeats 3000000 in
theorem actual_initial_extra_all_fresh_chart_factorial
    {m : ℕ} (paid : Finset (Fin m)) (D : ℝ) (hD : 0<D) (β : ℝ≥0∞)
    (a : I→Address R g os B) (fuel : I→ℕ)
    (hCap : ∀ i,(a i).1.history.back.length+fuel i≤B)
    (key : (Fin m)⊕(Σ i,{q // q∈Cone (a i)})↪Q)
    (slot : I→Fin m)
    (hPay : ∀ t : Fin m→ℝ,(∀ j,t j∈Icc (0:ℝ) 1) →
      (∏ i,failMass (a i) (fuel i) (t (slot i)))≤β*∏ j∈paid,weightENN D (t j)) :
    let box := {t : Fin m→ℝ | StrictMono t ∧ ∀ j,t j∈Icc (0:ℝ) 1}
    PriorityClockLaw.clockMeasure clockMeasure
      {x : Q→ℝ | (fun p=>x (key (.inl p)))∈box ∧
        ∀ i, (fun w : {q // q∈Cone (a i)}=>x (key (.inr ⟨i,w⟩)))∈
          freshCandidateConeMass (a i) (fuel i) (x (key (.inl (slot i))))}≤
      (β*(ENNReal.ofReal (1+2*D))^((Finset.univ \ paid).card)) *
        ((ENNReal.ofReal (paidWindowMass D 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  intro box
  let J : Set (Fin m→ℝ) := {x | StrictMono x}
  have hJ : MeasurableSet J := by
    change MeasurableSet {x : Fin m→ℝ | StrictMono x}
    simp only [StrictMono,ofPred_forall]
    apply MeasurableSet.iInter
    intro a
    apply MeasurableSet.iInter
    intro b
    by_cases h : a < b
    · simpa [h] using measurableSet_lt
        (measurable_pi_apply a : Measurable (fun x : Fin m→ℝ=>x a)) (measurable_pi_apply b)
    · simp [h]
  have hB : MeasurableSet box := by
    change MeasurableSet (J ∩ {x : Fin m → ℝ | ∀ j, x j ∈ Icc (0 : ℝ) 1})
    apply hJ.inter
    rw [ofPred_forall]
    exact MeasurableSet.iInter (fun j=>measurable_pi_apply j measurableSet_Icc)
  have h := actual_unequal_bank_gate_sections clockMeasure key box hB
    (fun i (t : Fin m→ℝ)=>freshCandidateConeMass (a i) (fuel i) (t (slot i)))
    (fun i=>measurable_fresh_candidate_cone_mass (a i) (fuel i) (fun t : Fin m→ℝ=>t (slot i)) (measurable_pi_apply _))
  have hMass (i : I) (t : Fin m→ℝ) := exact_fresh_candidate_cone_mass (a i) (fuel i) (hCap i) (t (slot i))
  rw [h]
  simp only [PriorityClockLaw.clockMeasure,hMass]
  let skip := Finset.univ \ paid
  let A := ENNReal.ofReal (1+2*D)
  let w (x : Fin m→ℝ) := ∏ j,weightENN D (x j)
  let μ := Measure.pi (fun _ : Fin m=>clockMeasure)
  rw [←lintegral_indicator hB]
  have hP : ∀ t,box.indicator (fun x=>∏ i,failMass (a i) (fuel i) (x (slot i))) t≤
      J.indicator (fun x=>β*A^skip.card*w x) t := by
    intro t
    by_cases ht : t∈box
    · rw [indicator_of_mem ht,indicator_of_mem ht.1]
      have hExtra : (1:ℝ≥0∞)≤A^skip.card * ∏ j∈skip,weightENN D (t j) := by
        rw [←Finset.prod_const,←Finset.prod_mul_distrib]
        simpa only [Finset.prod_const_one] using
          (Finset.prod_le_prod (s:=skip) (f:=fun _=>(1:ℝ≥0∞))
            (fun j _=>paid_weight_omitted_cost D hD.le (ht.2 j)))
      have hW : (∏ j∈skip,weightENN D (t j))*(∏ j∈paid,weightENN D (t j))=w t :=
        Finset.prod_sdiff (Finset.subset_univ _)
      calc
        _ ≤ β*∏ j∈paid,weightENN D (t j) := hPay t ht.2
        _ ≤ (β*∏ j∈paid,weightENN D (t j))*(A^skip.card*∏ j∈skip,weightENN D (t j)) := by
          simpa only [mul_one] using mul_le_mul_right hExtra (β*∏ j∈paid,weightENN D (t j))
        _ = _ := by rw [←hW]; ac_rfl
    · rw [indicator_of_notMem ht]
      exact zero_le
  refine (lintegral_mono hP).trans_eq ?_
  have hW : Measurable w := Finset.measurable_prod _ (fun j _=>
    (weightENN_measurable D).comp (measurable_pi_apply j))
  have hEq : μ.withDensity w=Measure.pi (fun _ : Fin m=>clockMeasure.withDensity (weightENN D)) := by
    apply pi_fin_withDensity (fun _=>ℝ) (fun _=>clockMeasure) (fun _=>weightENN D)
    · intro i; exact weightENN_measurable D
    · intro i; rw [unit_paid_pair_weight_marginal D hD]; exact ENNReal.ofReal_ne_top
  rw [lintegral_indicator hJ,lintegral_const_mul _ hW,←withDensity_apply _ hJ,hEq,unit_paid_pair_weight_ordered_pay D hD m]

end
end JSP960.TrueFourCycle

