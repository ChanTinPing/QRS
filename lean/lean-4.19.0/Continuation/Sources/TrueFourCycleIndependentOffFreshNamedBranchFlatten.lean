module

public import TrueFourCycleIndependentOffFreshTerminalMarkedCone
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set JSP960.BookPrivateCavity
open scoped ENNReal BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T]

/-- Coordinate rho=none is only the selected named occurrence. The
two independent cones below it still use their original type law. -/
def offFreshNamedBranchFlatten (C : Catalog (E:=E) (T:=T))
    (d : ℕ) (e : E) (a : T)
    (x : ℝ × (C.PrivateTape d (C.left e a) (some a) ×
      C.PrivateTape d (C.right e a) (some a))) :
    Option (C.GatedTapeIndex d (C.left e a) (some a) ⊕
      C.GatedTapeIndex d (C.right e a) (some a)) → ℝ
  | none => x.1
  | some (.inl l) => C.flattenGatedTape d (C.left e a) (some a) x.2.1 l
  | some (.inr r) => C.flattenGatedTape d (C.right e a) (some a) x.2.2 r

theorem off_fresh_named_branch_flatten_measure
    (C : Catalog (E:=E) (T:=T)) (μ : T→Measure ℝ)
    [∀ t,IsProbabilityMeasure (μ t)] (d : ℕ) (e : E) (a : T) :
    MeasurePreserving (offFreshNamedBranchFlatten C d e a)
      (offFreshOrdinaryMarkLaw C μ d e a)
      (Measure.pi (fun i =>
        match i with
        | none => clockMeasure
        | some (.inl l) => μ (C.gatedTapeTag d (C.left e a) (some a) l)
        | some (.inr r) => μ (C.gatedTapeTag d (C.right e a) (some a) r))) := by
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hL := gated_tape_flatten_measure C μ d (C.left e a) (some a)
  have hR := gated_tape_flatten_measure C μ d (C.right e a) (some a)
  have hF : Measurable (offFreshNamedBranchFlatten C d e a) := by
    apply measurable_pi_lambda
    rintro (_|j)
    · exact measurable_fst
    · rcases j with i|i
      · exact (measurable_pi_apply i).comp (hL.measurable.comp (measurable_fst.comp measurable_snd))
      · exact (measurable_pi_apply i).comp (hR.measurable.comp (measurable_snd.comp measurable_snd))
  refine ⟨hF,?_⟩
  symm
  let ν : Option (C.GatedTapeIndex d (C.left e a) (some a) ⊕
      C.GatedTapeIndex d (C.right e a) (some a)) → Measure ℝ
    | none => clockMeasure
    | some (.inl l) => μ (C.gatedTapeTag d (C.left e a) (some a) l)
    | some (.inr r) => μ (C.gatedTapeTag d (C.right e a) (some a) r)
  haveI : ∀ i, SigmaFinite (ν i) := by
    rintro (_|i)
    · change SigmaFinite clockMeasure
      infer_instance
    · cases i <;> simp only [ν] <;> infer_instance
  change Measure.pi ν = _
  apply Measure.pi_eq
  intro S hS
  let SL := Set.univ.pi (fun i=>S (some (.inl i)))
  let SR := Set.univ.pi (fun i=>S (some (.inr i)))
  have hSL : MeasurableSet SL := MeasurableSet.univ_pi (fun i=>hS _)
  have hSR : MeasurableSet SR := MeasurableSet.univ_pi (fun i=>hS _)
  have hE : offFreshNamedBranchFlatten C d e a ⁻¹' Set.univ.pi S =
      S none ×ˢ ((C.flattenGatedTape d (C.left e a) (some a) ⁻¹' SL) ×ˢ
        (C.flattenGatedTape d (C.right e a) (some a) ⁻¹' SR)) := by
    ext x
    simp only [SL,SR,Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
    constructor
    · intro h
      exact ⟨h none,fun i=>h (some (.inl i)),fun i=>h (some (.inr i))⟩
    · rintro ⟨h₀,hl,hr⟩ (_|i)
      · exact h₀
      · rcases i with i|i
        · exact hl i
        · exact hr i
  rw [Measure.map_apply hF (MeasurableSet.univ_pi hS),hE,
      offFreshOrdinaryMarkLaw,Measure.prod_prod,Measure.prod_prod,
      ←Measure.map_apply hL.measurable hSL,hL.map_eq,
      ←Measure.map_apply hR.measurable hSR,hR.map_eq]
  unfold SL SR
  rw [Measure.pi_pi,Measure.pi_pi,Fintype.prod_option,Fintype.prod_sum_type]

#print axioms off_fresh_named_branch_flatten_measure
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
