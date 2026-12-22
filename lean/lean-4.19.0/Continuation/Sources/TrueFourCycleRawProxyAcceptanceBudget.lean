module

-- Unverified source: actual, physical-roster acceptance envelope.
public import TrueFourCycleNormalizedGate
@[expose] public section

/-! The true disable-one shift is bounded by acceptance of the same
physical face, and those acceptance probabilities total at most one
in every live-edge row. No pointwise upper bound on the true survival
relative to the cavity profile is assumed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity
open MeasureTheory Filter Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def rawPhysicalAcceptanceMean (S : Finset Offer) (g : Graph) (T : Offer) (t : ℝ) : ℝ :=
  ∫ x,rawAcceptance S g T t x ∂(PriorityClockLaw.clockMeasure clockMeasure)

theorem raw_physical_acceptance_mem_unit (S : Finset Offer) (g : Graph) (T : Offer) (t : ℝ) :
    rawPhysicalAcceptanceMean S g T t ∈ Icc (0:ℝ) 1 := by
  let μ : Measure (S → ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  change (∫ x,rawAcceptance S g T t x ∂μ) ∈ Icc (0:ℝ) 1
  have hI : Integrable (rawAcceptance S g T t) μ :=
    integrable_scan_bit μ (measurable_rawAcceptance S g T t)
  constructor
  · apply integral_nonneg
    intro x
    unfold rawAcceptance pind
    split <;> norm_num
  · calc
      _ ≤ ∫ x : S→ℝ,(1:ℝ) ∂μ := integral_mono hI (integrable_const _) (fun x=>by
        unfold rawAcceptance pind
        split <;> norm_num)
      _ = _ := by simp

private theorem raw_proxy_indicator_interval (P : Prop) [Decidable P] :
    pind P ∈ Icc (0:ℝ) 1 := by
  unfold pind
  split <;> norm_num

private theorem raw_proxy_mem_before_filter {A : Type*} {S : Finset A}
    {P : A→Prop} (d : DecidablePred P) {x : A}
    (h : x∈@Finset.filter A P d S) : x∈S := by
  let : DecidablePred P := d
  exact (Finset.mem_filter.mp h).1

theorem raw_physical_acceptance_row_le_one (S : Finset Offer) (g : Graph) (hg : g.Nodup)
    (e : Edge) {t : ℝ} (ht : t ≤ 1) :
    (∑ T∈S.filter (fun T=>e∈T.edges),rawPhysicalAcceptanceMean S g T t)≤1 := by
  have hSum : (∑ T∈S.filter (fun T=>e∈T.edges),rawPhysicalAcceptanceMean S g T t) =
       pind (e∈g) - rawResourceMarginal S g e t := by
    rw [rawResourceMarginal_integral S g hg e ht]
    refine Finset.sum_congr (by ext T; simp only [Finset.mem_filter]) ?_
    intro T hT
    exact uniform_gate_acceptance_integral S g T (raw_proxy_mem_before_filter (P:=fun u=>e∈u.edges) _ hT) ht
  have hn : 0≤rawResourceMarginal S g e t := by
    unfold rawResourceMarginal
    apply integral_nonneg
    intro x
    unfold offSurvival
    dsimp only
    exact (raw_proxy_indicator_interval _).1
  have hp : pind (e∈g) ≤ 1 := by unfold pind; split <;> norm_num
  rw [hSum]
  linarith only [hn,hp]

private theorem raw_proxy_before_is_physical_cut (S : Finset Offer) (c : Offer→ℝ)
    (hc : InjOn c {u | u∈S.toList}) {s t : ℝ} (hst : s ≤ t)
    (hs : ∀ u∈S.toList,c u≠s) :
    beforeClock c (openedOrder S.toList c t) s = openedOrder S.toList c s := by
  rw [openedOrder_prefix (Finset.nodup_toList _) c hc hst,beforeClock,List.filter_append]
  have hA : ∀ u∈openedOrder S.toList c s,decide (c u<s)=true := by
    intro u hu
    have h := (mem_openedOrder _ _ _ _).mp hu
    exact decide_eq_true (lt_of_le_of_ne h.2 (hs u h.1))
  have hB : ∀ u∈(openedOrder S.toList c t).filter (fun u=>decide (s<c u)),
      ¬decide (c u<s)=true := by
    intro u hu hb
    exact lt_asymm (of_decide_eq_true (List.mem_filter.mp hu).2) (of_decide_eq_true hb)
  rw [List.filter_eq_self.mpr hA,List.filter_eq_nil_iff.mpr hB,List.append_nil]

theorem raw_proxy_mixed_gate_le_acceptance_integrand (S : Finset Offer) (T : Offer)
    (g : Graph) (e : Edge) {s t : ℝ} (hst : s ≤ t) :
    rawGateMixedMean S T g e t s ≤ gateEligibilityMean S g T s := by
  let μ : Measure (S → ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  have hM : Integrable (fun x=>offMixedSurvival S.toList (rosterClock S x) T g e t s) μ :=
    integrable_scan_bit μ ((measurable_offMixedSurvival_joint S T g e t).comp
      (measurable_id.prodMk measurable_const))
  have hE : Integrable (rawGateEligibility S g T s) μ :=
    integrable_scan_bit μ ((measurable_rawGateEligibility S g T).comp
      (measurable_id.prodMk measurable_const))
  unfold rawGateMixedMean gateEligibilityMean
  apply integral_mono_ae hM hE
  have hNo : ∀ᵐ x ∂μ, ∀ a, x a ≠ s := by
    rw [ae_all_iff]
    intro a
    exact Measure.ae_eval_ne (fun _ : S=>clockMeasure) a s
  filter_upwards [PriorityClockLaw.ae_injective (I:=S) clockMeasure,hNo] with x hI hn
  let c := rosterClock S x
  have hCI : InjOn c {u | u∈S.toList} := by
    intro a ha b hb hab
    have ha' := Finset.mem_toList.mp ha
    have hb' := Finset.mem_toList.mp hb
    exact congrArg Subtype.val (hI (by simpa only [c,rosterClock,dite_eq_left ha',dite_eq_left hb'] using hab))
  have hCS (a : Offer) (ha : a∈S.toList) : c a≠s := by
    have ha' := Finset.mem_toList.mp ha
    simpa only [c,rosterClock,dite_eq_left ha'] using hn ⟨a,ha'⟩
  unfold offMixedSurvival rawGateEligibility
  change pind (e ∈ (scan g (openedOrder S.toList c t)).1 ∧
      Eligible (scan g (beforeClock c (openedOrder S.toList c t) s)).1 T) ≤
    pind (Eligible (scan g (openedOrder S.toList c s)).1 T)
  rw [raw_proxy_before_is_physical_cut S c hCI hst hCS]
  by_cases hB : Eligible (scan g (openedOrder S.toList c s)).1 T
  · by_cases hA : e ∈ (scan g (openedOrder S.toList c t)).1 <;> simp [pind,hA,hB]
  · simp [pind,hB]

set_option maxHeartbeats 1500000 in
theorem raw_proxy_gate_shift_in_actual_acceptance (S : Finset Offer) (T : Offer)
    (hT : T∈S) (g : Graph) (hg : g.Nodup) {e : Edge} (he : e∈T.edges) {t : ℝ} (ht : t≤1) :
    rawResourceMarginal (S.erase T) g e t - rawResourceMarginal S g e t ∈
      Icc (0:ℝ) (rawPhysicalAcceptanceMean S g T t) := by
  rw [actual_single_gate_residual S T hT g hg he ht]
  let A := S.erase T
  let L := Ioc (0:ℝ) t
  let μ : Measure (A→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  have hF : (volume : Measure ℝ) L ≠ ⊤ := by simp [L,Real.volume_Ioc]
  have hMm : Measurable (rawGateMixedMean A T g e t) :=
    ((measurable_offMixedSurvival_joint A T g e t).stronglyMeasurable.integral_prod_left'
      (μ := μ)).measurable
  have hEm : Measurable (gateEligibilityMean A g T) :=
    (gateEligibilityMean_lipschitz A g T).continuous.measurable
  have hM (s : ℝ) : rawGateMixedMean A T g e t s ∈ Icc (0:ℝ) 1 := by
    unfold rawGateMixedMean
    change (∫ x,offMixedSurvival A.toList (rosterClock A x) T g e t s ∂μ) ∈ Icc (0:ℝ) 1
    have hI : Integrable (fun x=>offMixedSurvival A.toList (rosterClock A x) T g e t s) μ :=
      integrable_scan_bit μ ((measurable_offMixedSurvival_joint A T g e t).comp
        (measurable_id.prodMk measurable_const))
    have hUnit (x : A→ℝ) :
        offMixedSurvival A.toList (rosterClock A x) T g e t s ∈ Icc (0:ℝ) 1 := by
      unfold offMixedSurvival
      dsimp only
      exact raw_proxy_indicator_interval _
    refine ⟨integral_nonneg (fun x=>(hUnit x).1),?_⟩
    calc
      _ ≤ ∫ x : A→ℝ, (1:ℝ) ∂μ :=
        integral_mono hI (integrable_const _) (fun x=>(hUnit x).2)
      _ = _ := by simp
  have hE (s : ℝ) : gateEligibilityMean A g T s ∈ Icc (0:ℝ) 1 := by
    unfold gateEligibilityMean
    change (∫ x,rawGateEligibility A g T s x ∂μ) ∈ Icc (0:ℝ) 1
    have hI : Integrable (rawGateEligibility A g T s) μ :=
      integrable_scan_bit μ ((measurable_rawGateEligibility A g T).comp
        (measurable_id.prodMk measurable_const))
    have hUnit (x : A→ℝ) : rawGateEligibility A g T s x ∈ Icc (0:ℝ) 1 := by
      unfold rawGateEligibility
      exact raw_proxy_indicator_interval _
    refine ⟨integral_nonneg (fun x=>(hUnit x).1),?_⟩
    calc
      _ ≤ ∫ x : A→ℝ, (1:ℝ) ∂μ :=
        integral_mono hI (integrable_const _) (fun x=>(hUnit x).2)
      _ = _ := by simp
  constructor
  · exact integral_nonneg (fun s=>(hM s).1)
  · have hMi : IntegrableOn (rawGateMixedMean A T g e t) L volume :=
      Measure.integrableOn_of_bounded hF hMm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun s=>by
          rw [Real.norm_eq_abs,abs_of_nonneg (hM s).1]
          exact (hM s).2)
    have hEi : IntegrableOn (gateEligibilityMean A g T) L volume :=
      Measure.integrableOn_of_bounded hF hEm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun s=>by
          rw [Real.norm_eq_abs,abs_of_nonneg (hE s).1]
          exact (hE s).2)
    unfold rawPhysicalAcceptanceMean
    rw [uniform_gate_acceptance_integral S g T hT ht]
    exact setIntegral_mono_on hMi hEi measurableSet_Ioc
      (fun _ hs=>raw_proxy_mixed_gate_le_acceptance_integrand A T g e hs.2)

#print axioms raw_proxy_gate_shift_in_actual_acceptance
end
end JSP960.TrueFourCycle
