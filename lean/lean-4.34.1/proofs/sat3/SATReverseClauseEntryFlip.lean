module

public import SATReverseClauseTrueWordPush
public import SATEnergyActualSharedWordPalm
@[expose] public section

/-! Hiding the clause entrance sign: the independent mark law is
transported by flipping just that slot. Exit signs remain unchanged,
so the variable children may condition on their own publicly read signs. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory 
open Set MeasureTheory ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def flipEntry (z : ClauseMarkWorld) : ClauseMarkWorld :=
  (z.1,fun i=>if i=z.1 then !(z.2 i) else z.2 i)

theorem flipEntry_inv : Function.Involutive flipEntry := by
  intro z
  refine Prod.ext rfl ?_
  funext i
  by_cases h : i=z.1 <;> simp [flipEntry,h]

theorem clauseMark_atom (z : ClauseMarkWorld) :
    clausePortMarkIntensity {z}=(ENNReal.ofReal (1/2))^3 := by
  have h : ({z} : Set ClauseMarkWorld)={z.1} ×ˢ {z.2} := by
    ext w
    simp only [mem_singleton_iff,mem_prod]
    exact Prod.ext_iff
  have hF (b : Bool) : probeMeasure fairBitLaw {b}=ENNReal.ofReal (1/2) := by
    cases b <;> simp [fairBitLaw_as_measure,_root_.smul_apply,_root_.add_apply,
      smul_eq_mul,Measure.dirac_apply']
  rw [clausePortMarkIntensity,h,Measure.prod_prod,clauseSignLaw,Measure.pi_singleton]
  simp [hF]

theorem flipEntry_preserving : MeasurePreserving flipEntry clausePortMarkIntensity
    clausePortMarkIntensity := by
  refine ⟨measurable_of_countable _,?_⟩
  apply Measure.ext_of_singleton
  intro z
  have he : flipEntry ⁻¹' {z}={flipEntry z} := by
    ext w
    exact ⟨fun e=>(flipEntry_inv w).symm.trans (congrArg flipEntry e),
      fun e=>(congrArg flipEntry e).trans (flipEntry_inv z)⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),he,
    clauseMark_atom,clauseMark_atom]

theorem flipEntry_conditioned (s : Bool) :
    MeasurePreserving flipEntry
      (ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign s))
      (ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign (!s))) := by
  have he : flipEntry ⁻¹' knownClauseEntrySign (!s)=knownClauseEntrySign s := by
    ext z
    simp [knownClauseEntrySign,flipEntry]
  refine ⟨measurable_of_countable _,?_⟩
  ext U hU
  have hP := flipEntry_preserving
  rw [Measure.map_apply hP.measurable hU,cond_apply (knownClauseEntrySign_measurable s),
    cond_apply (knownClauseEntrySign_measurable (!s)),← he,← Set.preimage_inter,
    hP.measure_preimage (knownClauseEntrySign_measurable (!s)).nullMeasurableSet,
    hP.measure_preimage ((knownClauseEntrySign_measurable (!s)).inter hU).nullMeasurableSet]

#print axioms flipEntry_conditioned
end Response.SATModel.ReverseReport
