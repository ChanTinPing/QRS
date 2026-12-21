module

public import TrueFourCycleNativeGenericFreshBank
public import BookSingleSurvivalCandidateIntegral
@[expose] public section

/-! A common unread bank can carry arbitrary (including named
core) pinned marks and literal rawFailed competitor cones.
All clocks are still original coordinates, and the paid weight
remains the same physical first-row failure mass. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival.FirstRead JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {R I P Q : Type*} [Fintype R] [Fintype I] [Fintype P] [Fintype Q]
variable {g : Graph} {os : List Offer} {B : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance (a : Address R g os B) : DecidablePred (fun q=>q∈Cone a) := Classical.decPred _

def freshCandidateConeMass (a : Address R g os B) (fuel : ℕ) (cut : ℝ) :
    Set ({q // q∈Cone a}→ℝ) := by
  classical
  exact {y | y ⟨a,self_cone a⟩ < cut → rawFailed a fuel (fillUnread (fun q=>q∈Cone a) y)}

theorem measurable_fresh_candidate_cone_mass
    (a : Address R g os B) (fuel : ℕ)
    {Y : Type*} [MeasurableSpace Y] (cut : Y→ℝ) (hCut : Measurable cut) :
    MeasurableSet {x : Y×({q // q∈Cone a}→ℝ) | x.2∈freshCandidateConeMass a fuel (cut x.1)} := by
  classical
  have hU : MeasurableSet {x : Y×({q // q∈Cone a}→ℝ) | x.2 ⟨a,self_cone a⟩ < cut x.1} :=
    measurableSet_lt ((measurable_pi_apply _).comp measurable_snd) (hCut.comp measurable_fst)
  have hV := rawFailed_measurable a fuel
    (fun (x : Y×({q // q∈Cone a}→ℝ))=>fillUnread (fun q=>q∈Cone a) x.2)
    (fun _=>(measurable_fillUnread (fun q=>q∈Cone a) _).comp measurable_snd)
  convert hU.compl.union hV using 1
  ext x
  simp only [freshCandidateConeMass,mem_setOf_eq,mem_union,mem_compl_iff]
  tauto

theorem exact_fresh_candidate_cone_mass
    (a : Address R g os B) (fuel : ℕ)
    (hCap : a.1.history.back.length+fuel≤B) (cut : ℝ) :
    (Measure.pi (fun _ : {q // q∈Cone a}=>clockMeasure)) (freshCandidateConeMass a fuel cut)=
      failMass a fuel cut := by
  classical
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let key : {q // q∈Cone a}↪Address R g os B := ⟨Subtype.val,Subtype.val_injective⟩
  let f (x : Address R g os B→ℝ) (q : {q // q∈Cone a}) := x q.val
  have hM := clock_marginal_embedding clockMeasure key
  have hA : MeasurableSet (freshCandidateConeMass a fuel cut) := by
    change MeasurableSet ((fun y : {q // q∈Cone a}→ℝ => ((),y))⁻¹'
      {x : Unit×({q // q∈Cone a}→ℝ) | x.2∈freshCandidateConeMass a fuel cut})
    exact (measurable_fresh_candidate_cone_mass a fuel (fun _ : Unit=>cut) measurable_const).preimage
      (measurable_const.prodMk measurable_id)
  have hEq : f⁻¹'(freshCandidateConeMass a fuel cut)={get | get a<cut → rawFailed a fuel get} := by
    ext x
    have hw (q : Address R g os B) (hq : q∈Cone a) :
        fillUnread (fun q=>q∈Cone a) (f x) q=x q := by simp [f,fillUnread,hq]
    unfold freshCandidateConeMass
    simp only [mem_preimage,mem_setOf_eq,f,Subtype.coe_mk]
    have hU : rawFailed a fuel (fillUnread (fun q=>q∈Cone a) (f x)) ↔ rawFailed a fuel x := by
      unfold rawFailed
      rw [branch_congr a fuel hCap _ _ hw]
    exact imp_congr_right (fun _=>hU)
  rw [failMass,←hEq]
  exact (hM.measure_preimage hA.nullMeasurableSet).symm

set_option maxHeartbeats 2000000 in
theorem named_and_private_pins_with_actual_fresh_competitors
    (a : I→Address R g os B) (fuel : I→ℕ)
    (hCap : ∀ i,(a i).1.history.back.length+fuel i≤B)
    (slot : I→P) (F : Set (P→ℝ)) (hF : MeasurableSet F) :
    let W := fun i=>{q // q∈Cone (a i)}
    ∀ key : P⊕(Σ i,W i)↪Q,
    PriorityClockLaw.clockMeasure clockMeasure
      {x : Q→ℝ | (fun p=>x (key (.inl p)))∈F ∧
        ∀ i, x (key (.inr ⟨i,⟨a i,self_cone _⟩⟩))<x (key (.inl (slot i))) →
          rawFailed (a i) (fuel i) (fillUnread (fun q=>q∈Cone (a i))
            (fun w : W i=>x (key (.inr ⟨i,w⟩))))} =
    ∫⁻ t in F,∏ i,failMass (a i) (fuel i) (t (slot i))
       ∂(PriorityClockLaw.clockMeasure clockMeasure) := by
  classical
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  intro W key
  have h := actual_unequal_bank_gate_sections clockMeasure key F hF
    (fun i (t : P→ℝ)=>freshCandidateConeMass (a i) (fuel i) (t (slot i)))
    (fun i=>measurable_fresh_candidate_cone_mass (a i) (fuel i) (fun t : P→ℝ=>t (slot i)) (measurable_pi_apply _))
  refine h.trans (lintegral_congr (fun t=>?_))
  exact Finset.prod_congr rfl (fun i _=>exact_fresh_candidate_cone_mass (a i) (fuel i) (hCap i) _)

end
end JSP960.TrueFourCycle

