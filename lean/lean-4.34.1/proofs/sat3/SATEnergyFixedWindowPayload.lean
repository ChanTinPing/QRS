module

public import SATEnergyFixedWindowToll
@[expose] public section

/-! A finite refinement of the incoming public edge, retaining the
conjunctions on the root variable's other sockets. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ProbabilityTheory

def payload (p : BareTriple) (r : MarkedTriple) := (pulses p.1 r.1,R r)
theorem payload_m (p : BareTriple) : Measurable (payload p) :=
  ((pulses_m p.1).comp measurable_fst).prodMk R_m

theorem payload_split :
    ∀ᵐ p ∂clauseBareLaw, ∀ᵐ r ∂clauseLegalMeasure p,
      cond (clauseLegalMeasure p) (payload p ⁻¹' {payload p r}) =
        (cond (halfFullKernel p.1) (pulses p.1 ⁻¹' {pulses p.1 r.1})).prod (cHalf (p,r)) := by
  filter_upwards [clauseLegalMeasure_is_cond,Measure.quasiMeasurePreserving_fst.ae halfMatched_ae,
    Measure.ae_ae_of_ae_compProd actualRootedClause_matches] with p hc ha hl
  filter_upwards [hl] with r hr
  have hh : matchedHalfCondition (p.1,r.1) := hr.2 0
  let D := pulses p.1 ⁻¹' {pulses p.1 r.1}
  let E := D ∩ variableBitEvent (R r).1
  have hm : MeasurableSet E :=
    ((measurableSet_singleton _).preimage (pulses_m p.1)).inter (variableBitEvent_measurable _)
  have hs : E ×ˢ clauseBitEvent (R r).2 ⊆ allFalseMarksᶜ := by
    have hk : ¬((R r).1=true ∧ (R r).2=true) := fun ⟨a,b⟩ =>
      hr.1 ⟨a,(Bool.and_eq_true _ _).mp b⟩
    exact fun w hw => edgeBitPair_subset_legal _ _ hk ⟨hw.1.2,hw.2⟩
  have he : payload p ⁻¹' {payload p r} = E ×ˢ clauseBitEvent (R r).2 := by
    ext u
    change (pulses p.1 u.1,R u) = (pulses p.1 r.1,R r) ↔
      (pulses p.1 u.1 = pulses p.1 r.1 ∧ (R u).1 = (R r).1) ∧ (R u).2 = (R r).2
    rw [Prod.mk.injEq,Prod.ext_iff,and_assoc]
  have heq : E =ᵐ[halfFullKernel p.1] D := by
    filter_upwards [ha] with u hu
    exact ⟨fun h => h.1,fun h => ⟨h,Bool.eq_iff_iff.mpr (by
      change pulses p.1 u = pulses p.1 r.1 at h
      change rootWarning u=true ↔ rootWarning r.1=true
      rw [pulse_root hu,pulse_root hh,h])⟩⟩
  have hR := Measure.restrict_congr_set heq
  have hMass : halfFullKernel p.1 E = halfFullKernel p.1 D := by
    have hg := congrArg (fun μ : Measure MarkedPath=>μ Set.univ) hR
    simpa only [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] using hg
  have heD : cond (halfFullKernel p.1) E = cond (halfFullKernel p.1) D := by
    unfold ProbabilityTheory.cond
    rw [hMass,hR]
  rw [he,hc,rawClauseKernel,Kernel.parallelComp_apply,Kernel.parallelComp_apply,
    cond_kept_then_rect _ _ hm (clauseBitEvent_measurable _) allFalseMarks_measurable.compl hs,heD]
  rfl

theorem view_congr (s : Bool) {p : BareTriple} {r u : MarkedTriple}
    (h : R u=R r) : view s (p,u)=view s (p,r) := by
  apply Subtype.ext
  funext d
  change (s,_,R u) = (s,_,R r)
  rw [h]
  rfl

#print axioms payload_split
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
