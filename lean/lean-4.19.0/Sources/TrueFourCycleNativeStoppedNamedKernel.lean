module

public import TrueFourCycleNativeMeasuredFreshHorizons
public import TrueFourCycleNativeUnifiedScopeEmbedding
@[expose] public section

/-! The independent suffix bank is selected before compiling a
fixed decoded cell, and may hold both as-yet unread named core
clocks and ordinary private clocks. Previously read clocks enter
only as outer parameters of the actual joint kernel. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival.FirstRead JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {R I P O A : Type*} [Fintype R] [Fintype I] [Fintype P] [Fintype O] [DecidableEq O] [Countable A]
variable {g : Graph} {os : List Offer} {B : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance (a : Address R g os B) : DecidablePred (fun q=>q∈Cone a) := Classical.decPred _

set_option maxHeartbeats 3000000 in
theorem actual_stopped_scope_named_fresh_kernel
    (G : Program O ℝ A)
    (hG : MeasurableFibers (G.run : (O→ℝ)→List O×A))
    (read : Finset O) (accept : List O×A→Prop)
    (a : I→Address R g os B) (fuel : I→ℕ)
    (hCap : ∀ i,(a i).1.history.back.length+fuel i≤B)
    (key : P⊕(Σ i,{q // q∈Cone (a i)})↪{o : O // o∉read})
    (allowed : Set (({o : O // o∈read}→ℝ)×(P→ℝ))) (hA : MeasurableSet allowed)
    (horizon : (({o : O // o∈read}→ℝ)×(P→ℝ))→I→ℝ)
    (hHor : ∀ i,Measurable (fun t=>horizon t i)) :
    let L := {o : O // o∈read}→ℝ
    let N := {o : O // o∉read}→ℝ
    let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : O=>ℝ) (fun o=>o∈read)
    let θ := (Measure.pi (fun _ : {o : O // o∈read}=>clockMeasure)).restrict
      (stoppedScopeLocal G read accept)
    let pin (z : L×N) (p : P) := z.2 (key (.inl p))
    let E := {z : L×N | (z.1,pin z)∈allowed ∧
      ∀ i,(fun w : {q // q∈Cone (a i)}=>z.2 (key (.inr ⟨i,w⟩)))∈
        freshCandidateConeMass (a i) (fuel i) (horizon (z.1,pin z) i)}
    Measure.map split ((PriorityClockLaw.clockMeasure clockMeasure).restrict
      (stoppedScopeCell G read accept)) E =
       ∫⁻ y, (∫⁻ t in Prod.mk y ⁻¹'allowed,∏ i,failMass (a i) (fuel i) (horizon (y,t) i)
          ∂(PriorityClockLaw.clockMeasure clockMeasure)) ∂θ := by
  classical
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  intro L N split θ pin E
  have hP : Measurable pin := measurable_pi_lambda _ (fun _=>(measurable_pi_apply _).comp measurable_snd)
  have hPair : Measurable (fun z : L×N=>(z.1,pin z)) := measurable_fst.prodMk hP
  have hRow (i : I) : Measurable (fun z : L×N=>fun w : {q // q∈Cone (a i)}=>z.2 (key (.inr ⟨i,w⟩))) :=
    measurable_pi_lambda _ (fun _=>(measurable_pi_apply _).comp measurable_snd)
  have hE : MeasurableSet E := by
    have hEq : E=(fun z : L×N=>(z.1,pin z))⁻¹'allowed ∩ ⋂ i,
      (fun z : L×N=>((z.1,pin z),fun w : {q // q∈Cone (a i)}=>z.2 (key (.inr ⟨i,w⟩))))⁻¹'
        {u : (L×(P→ℝ))×({q // q∈Cone (a i)}→ℝ) |
          u.2∈freshCandidateConeMass (a i) (fuel i) (horizon u.1 i)} := by
      ext z
      simp [E]
    rw [hEq]
    exact (hA.preimage hPair).inter (MeasurableSet.iInter (fun i=>
      (measurable_fresh_candidate_cone_mass (a i) (fuel i) (fun t=>horizon t i) (hHor i)).preimage
        (hPair.prodMk (hRow i))))
  have hK := stopped_program_product_kernel G read accept hG clockMeasure
  change (Measure.map split ((PriorityClockLaw.clockMeasure clockMeasure).restrict
    (stoppedScopeCell G read accept))) E=_
  rw [hK,Measure.prod_apply hE]
  apply lintegral_congr
  intro y
  have hF : MeasurableSet (Prod.mk y ⁻¹'allowed) := (measurable_const.prodMk measurable_id) hA
  have hh (i : I) : Measurable (fun t : P→ℝ=>horizon (y,t) i) :=
    (hHor i).comp (measurable_const.prodMk measurable_id)
  exact named_and_private_fresh_competitors_with_measurable_horizons a fuel hCap
    (fun t i=>horizon (y,t) i) hh _ hF key

end
end JSP960.TrueFourCycle

