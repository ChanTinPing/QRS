module

public import TrueFourCycleIndependentOffFreshNamedBranchFlatten
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set JSP960.BookPrivateCavity
open scoped ENNReal BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T]

/-- The marked cone probability is the ordinary no-hit factor under
the *actual* occurrence-product law, provided decode supplies the
coordinate equivalence and literal preimage. No per-type reweighting
of a descendant is allowed. -/
theorem off_fresh_named_cone_failure_mass
    (C : Catalog (E:=E) (T:=T)) (μ : T→Measure ℝ)
    [∀ t,IsProbabilityMeasure (μ t)] (d : ℕ) (e : E) (a : T) (s : ℝ)
    {I : Type} [Fintype I] (ν : I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (ν i)]
    (f : Option (C.GatedTapeIndex d (C.left e a) (some a) ⊕
      C.GatedTapeIndex d (C.right e a) (some a)) ≃ I)
    (hν : ∀ i, ν (f i) = match i with
      | none => clockMeasure
      | some (.inl l) => μ (C.gatedTapeTag d (C.left e a) (some a) l)
      | some (.inr r) => μ (C.gatedTapeTag d (C.right e a) (some a) r))
    (A : Set (I→ℝ)) (hA : MeasurableSet A)
    (hDec : ∀ x, (fun i=>offFreshNamedBranchFlatten C d e a x (f.symm i))∈A ↔
      x∉C.gatedHit d e a s) :
    (Measure.pi ν) A = 1-C.gatedRegularHit μ d e a s := by
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let F := (fun x i=>offFreshNamedBranchFlatten C d e a x (f.symm i))
  have hP := off_fresh_named_branch_flatten_measure C μ d e a
  have hP' : MeasurePreserving (offFreshNamedBranchFlatten C d e a)
      (offFreshOrdinaryMarkLaw C μ d e a) (Measure.pi (fun i=>ν (f i))) := by
    rw [show (fun i => ν (f i)) = _ from funext hν]
    exact hP
  have hRe := MeasureTheory.measurePreserving_piCongrLeft ν f
  have hF : ((MeasurableEquiv.piCongrLeft (fun _ : I=>ℝ) f) ∘
      offFreshNamedBranchFlatten C d e a) = F := by
    funext x i
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [Function.comp_apply]
    simp only [F,Equiv.symm_apply_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply f _ j
  have hMap : MeasurePreserving F (offFreshOrdinaryMarkLaw C μ d e a) (Measure.pi ν) := by
    rw [←hF]
    exact hRe.comp hP'
  rw [←hMap.measure_preimage hA.nullMeasurableSet]
  have hPre : F ⁻¹' A = (C.gatedHit d e a s)ᶜ := Set.ext hDec
  letI : IsProbabilityMeasure (offFreshOrdinaryMarkLaw C μ d e a) := by
    unfold offFreshOrdinaryMarkLaw
    infer_instance
  rw [hPre,measure_compl (measurable_gated_hit C d e a s) (measure_ne_top _ _),measure_univ,
    off_fresh_terminal_ordinary_hit_exact]

#print axioms off_fresh_named_cone_failure_mass
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
