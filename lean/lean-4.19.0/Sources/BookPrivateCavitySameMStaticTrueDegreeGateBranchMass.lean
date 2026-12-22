module

public import BookPrivateCavitySameMStaticTrueDegreeGateSingleBranch
public import BookPrivateCavitySameMStaticTrueDegreeGateActualClockSurvival
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

def degreeGateDirectTapeExtend (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (x : {i // i∈degreeGateDirectRoster T d e p} → ℝ) (q : DegreeGateWordOffer) : ℝ :=
  if h : q∈degreeGateDirectRoster T d e p then x ⟨q,h⟩ else 0

theorem degree_gate_branch_measurable (T : Finset Offer) (d : ℕ) (e : Edge)
    {X : Type*} [MeasurableSpace X] (C : X → DegreeGateWordOffer → ℝ)
    (s : X → ℝ) (t : Offer) (hs : Measurable s) (hC : ∀ q,Measurable (fun x=>C x q)) :
    MeasurableSet {x | degreeGateCandidateFailure T d e (C x) (s x) t} := by
  unfold degreeGateCandidateFailure
  rw [←Set.compl_ofPred,Set.ofPred_or,Set.ofPred_and,Set.ofPred_and]
  apply MeasurableSet.compl
  apply (measurableSet_eq_fun (hC ([],t)) measurable_const).union
  apply (measurableSet_lt measurable_const (hC ([],t))).inter
  apply (measurableSet_le (hC ([],t)) hs).inter
  simpa only [←Set.ofPred_forall] using (MeasurableSet.iInter fun (r : Edge)=>
    MeasurableSet.iInter fun (_ : r∈degreeGateFirstChildren e t)=>
      degree_gate_measurable_direct_survives T d r (some t)
        (fun x=>C x∘degreeGatePrependCandidate [(t,r)]) (fun x=>C x ([],t))
        (hC ([],t)) (fun q=>hC _))

theorem degree_gate_direct_tape_measure (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (μ : Offer→Measure ℝ) [∀ q,IsProbabilityMeasure (μ q)] :
    let K := degreeGateEdgeCatalog T
    let g := degreeGateCatalogRosterEquiv T d e p
    MeasurePreserving (fun x : K.PrivateTape d e p=>fun j=>
      K.flattenGatedTape d e p x (g.symm j)) (K.gatedTapeLaw μ d e p)
        (Measure.pi fun j : {i // i∈degreeGateDirectRoster T d e p}=>μ j.1.2) := by
  intro K g
  have hTy : ∀ i,μ (K.gatedTapeTag d e p i)=μ (g i).1.2 :=
    fun i=>congrArg μ (degree_gate_catalog_address_tag T d e p i).symm
  have hFlat := gated_tape_flatten_measure K μ d e p
  rw [congrArg Measure.pi (funext hTy)] at hFlat
  have hRe := MeasureTheory.measurePreserving_piCongrLeft
    (fun j : {i // i∈degreeGateDirectRoster T d e p} => μ j.1.2) g
  have hF : ((MeasurableEquiv.piCongrLeft (fun _ : {i // i∈degreeGateDirectRoster T d e p}=>ℝ) g) ∘
      K.flattenGatedTape d e p) = (fun x j=>K.flattenGatedTape d e p x (g.symm j)) := by
    funext x j
    obtain ⟨i,rfl⟩ := g.surjective j
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply g _ i
  rw [←hF]
  exact hRe.comp hFlat

theorem degree_gate_actual_one_candidate_mass (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (μ : Offer → Measure ℝ) [∀ q,IsProbabilityMeasure (μ q)]
    (a : (degreeGateEdgeCatalog T).privateOffers e p) (s : ℝ) :
    (Measure.pi fun j : ↥(degreeGateDirectRoster T (d+1) e p)=>μ j.1.2)
      {x | degreeGateCandidateFailure T d e (degreeGateDirectTapeExtend T (d+1) e p x) s a.1} =
    1 - (degreeGateEdgeCatalog T).gatedBranchLaw μ d e a.1
      ((degreeGateEdgeCatalog T).gatedHit d e a.1 s) := by
  let K := degreeGateEdgeCatalog T
  let g := degreeGateCatalogRosterEquiv T (d+1) e p
  let F (x : K.PrivateTape (d+1) e p) (j : {i // i∈degreeGateDirectRoster T (d+1) e p}) :=
    K.flattenGatedTape (d+1) e p x (g.symm j)
  let E := {x | degreeGateCandidateFailure T d e (degreeGateDirectTapeExtend T (d+1) e p x) s a.1}
  have hE : MeasurableSet E := by
    apply degree_gate_branch_measurable T d e _ _ _ measurable_const
    intro q
    by_cases h : q∈degreeGateDirectRoster T (d+1) e p
    · simpa [degreeGateDirectTapeExtend,h] using
        (measurable_pi_apply (⟨q,h⟩ : {i // i∈degreeGateDirectRoster T (d+1) e p}))
    · simp only [degreeGateDirectTapeExtend,dite_eq_right h]
      exact measurable_const
  change (Measure.pi _) E = _
  rw [←(degree_gate_direct_tape_measure T (d+1) e p μ).measure_preimage hE.nullMeasurableSet]
  change (K.gatedTapeLaw μ (d+1) e p) (F ⁻¹' E) = _
  have hC : F ⁻¹' E = Function.eval a ⁻¹' (K.gatedHit d e a.1 s)ᶜ := by
    ext x
    apply degree_gate_candidate_failure_private_tape T d e p _ s x a
    intro q
    change degreeGateDirectTapeExtend T (d+1) e p (F x) (g q).1 = _
    rw [degreeGateDirectTapeExtend,dite_eq_left (g q).2]
    change K.flattenGatedTape (d+1) e p x (g.symm (g q)) = _
    rw [Equiv.symm_apply_apply]
  rw [hC,Catalog.gatedTapeLaw,←univ_pi_update_univ]
  change (Measure.pi (fun b : K.privateOffers e p=>K.gatedBranchLaw μ d e b.1))
    (Set.univ.pi (Function.update (fun _=>Set.univ) a (K.gatedHit d e a.1 s)ᶜ)) = _
  rw [Measure.pi_pi]
  rw [Finset.prod_eq_single a]
  · simp only [Function.update_self]
    rw [measure_compl (measurable_gated_hit K d e a.1 s) (measure_ne_top _ _),measure_univ]
  · intro b _ hba
    rw [Function.update_of_ne hba,measure_univ]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
