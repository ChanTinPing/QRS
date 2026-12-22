module

public import BookPrivateCavitySameMStaticTrueDegreeGateDisjointSubTape
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Exact variable-horizon Fubini law for the actual finite clock geometry.
The full off-path cone has its own product clock cube; selected path
clocks and different cones need only satisfy the proved disjointness. -/
theorem degree_gate_actual_off_path_witness_exception_mass (T : Finset Offer) (d : ℕ)
    (e : Edge) (p : Option Offer) (μ : Offer→Measure ℝ) [∀ t,IsProbabilityMeasure (μ t)]
    (P O : Finset DegreeGateWordOffer) (hP : P ⊆ degreeGateDirectRoster T d e p)
    (hO : O ⊆ degreeGateDirectRoster T d e p)
    (hDisj : ∀ a∈O,∀ b∈O,a≠b→Disjoint ({z | DegreeGateClockCone a z}:Set DegreeGateWordOffer)
      {z | DegreeGateClockCone b z})
    (hAvoid : ∀ a∈O,∀ b∈P,¬DegreeGateClockCone a b)
    (ν : DegreeGateWordOffer→Measure ℝ) [∀ u,IsProbabilityMeasure (ν u)]
    (hν : ∀ o∈O,∀ u,DegreeGateClockCone o u→ν u=μ u.2)
    (A : Set (↥P→ℝ)) (hA : MeasurableSet A)
    (time : ↥O→(↥P→ℝ)→ℝ) (hTime : ∀ o,Measurable (time o)) :
    let G := degreeGateDirectRoster T d e p
    let K := degreeGateEdgeCatalog T
    let g : ↥P→↥G := fun z=>⟨z.1,hP z.2⟩
    (Measure.pi fun z : ↥G=>ν z.1)
      {x | (fun a=>x (g a))∈A ∧ ∀ o : ↥O,
        degreeGateFiniteConeFailure T d e (degreeGateDirectTapeExtend T d e p x)
          (time o (fun a=>x (g a))) o.1} =
      ∫⁻ y in A, ∏ o : ↥O, (1-
        K.gatedBranchLaw μ (d-o.1.1.length-1) (degreeGateWordEnd e o.1.1) o.1.2
          (K.gatedHit (d-o.1.1.length-1) (degreeGateWordEnd e o.1.1) o.1.2 (time o y)))
          ∂(Measure.pi fun z : ↥P=>ν z.1) := by
  intro G K g
  let B (o : ↥O) := {z : ↥G // DegreeGateClockCone o.1 z.1}
  let b (o : ↥O) : B o→↥G := Subtype.val
  have hb : Function.Injective (fun i : Σ o,B o=>b i.1 i.2) := by
    rintro ⟨o,a⟩ ⟨q,c⟩ h
    change a.1=c.1 at h
    have hh := congrArg (Subtype.val : ↥G→DegreeGateWordOffer) h
    have hoq : o=q := by
      apply Subtype.ext
      by_contra hne
      exact Set.disjoint_left.mp (hDisj _ o.2 _ q.2 hne) a.2 (hh.symm ▸ c.2)
    subst q
    exact congrArg (Sigma.mk o) (Subtype.ext h)
  have hgp : Function.Injective g := by
    intro a c h
    have h' := congrArg (Subtype.val : ↥G→DegreeGateWordOffer) h
    exact Subtype.ext h'
  have hsep (q : ↥P) (o : ↥O) (a : B o) : g q ≠ b o a := by
    intro h
    have h' := congrArg (Subtype.val : ↥G→DegreeGateWordOffer) h
    exact hAvoid _ o.2 _ q.2 (h'.symm ▸ a.2)
  have hm := degree_gate_independent_subtape g b hgp hb hsep (fun z=>ν z.1)
  let c (o : ↥O) : B o→DegreeGateWordOffer := fun z=>z.1.1
  let C (o : ↥O) : Set ((↥P→ℝ) × (B o→ℝ)) :=
    {xy | degreeGateFiniteConeFailure T d e (degreeGateRestrictedTapeExtend (c o) xy.2) (time o xy.1) o.1}
  have hC (o : ↥O) : MeasurableSet (C o) :=
    degree_gate_branch_measurable T (d-o.1.1.length-1) (degreeGateWordEnd e o.1.1) _ _ o.1.2
      ((hTime o).comp measurable_fst)
      (fun z=>(degree_gate_restricted_tape_measurable (c o) (degreeGatePrependCandidate o.1.1 z)).comp measurable_snd)
  let E : Set ((↥P→ℝ) × ((o : ↥O)→B o→ℝ)) :=
    {z | z.1∈A ∧ ∀ o,(z.1,z.2 o)∈C o}
  have hE : MeasurableSet E := by
    change MeasurableSet ((Prod.fst ⁻¹' A) ∩ {z : (↥P→ℝ) × ((o : ↥O)→B o→ℝ) | ∀ o,(z.1,z.2 o)∈C o})
    apply (hA.preimage measurable_fst).inter
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun o=>(hC o).preimage
      (measurable_fst.prodMk ((measurable_pi_apply o).comp measurable_snd)))
  have hRe : degreeGateIndependentSubTape g b ⁻¹' E =
      {x | (fun a=>x (g a))∈A ∧ ∀ o : ↥O,
        degreeGateFiniteConeFailure T d e (degreeGateDirectTapeExtend T d e p x)
          (time o (fun a=>x (g a))) o.1} := by
    ext x
    change ((fun a=>x (g a))∈A ∧ ∀ o : ↥O,_) ↔ _
    apply and_congr Iff.rfl (forall_congr' (fun o=>?_))
    change degreeGateFiniteConeFailure T d e (degreeGateRestrictedTapeExtend (c o) (fun j=>x (b o j))) _ o.1 ↔ _
    apply degree_gate_finite_cone_failure_congr T d e p _ _ _ _ (hO o.2)
    intro z hz hC
    let i : B o := ⟨⟨z,hz⟩,hC⟩
    have hi : c o i=z := rfl
    have hci : Function.Injective (c o) := Subtype.val_injective.comp Subtype.val_injective
    rw [←hi,degreeGateRestrictedTapeExtend,hci.extend_apply]
    simp [degreeGateDirectTapeExtend,c,i,b,hz]
  rw [←hRe,hm.measure_preimage hE.nullMeasurableSet]
  change (((Measure.pi fun z : ↥P=>ν z.1)).prod
    (Measure.pi fun o=>Measure.pi fun j : B o=>ν (c o j))) E = _
  rw [degree_gate_path_off_blocks_fubini _ _ A hA C hC]
  apply lintegral_congr
  intro y
  apply Finset.prod_congr rfl
  intro o _
  have hRaw : (fun j : B o=>ν (c o j)) = (fun j : B o=>μ (c o j).2) :=
    funext (fun j=>hν o.1 o.2 (c o j) j.2)
  rw [hRaw]
  have h := degree_gate_cone_candidate_mass T d e p μ o.1.1 o.1.2 (hO o.2) (time o y)
  exact h

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
