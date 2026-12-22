module

public import TrueFourCycleIndependentOffFreshTerminalMarkedCone
public import BookPrivateCavitySameMStaticTrueDegreeGateActualPathFubini
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Same typed product tape with an *occurrence-indexed* law. This
supports two unforced terminal candidate roots while leaving the
remaining coordinates at their original type-dependent dial. -/
theorem off_fresh_occurrence_blocks_fubini
    {I P J : Type*} {B : J→Type*}
    [Fintype I] [Fintype P] [Fintype J] [∀ j,Fintype (B j)]
    (g : P→I) (b : (j : J)→B j→I)
    (hg : Function.Injective g)
    (hb : Function.Injective (fun i : Σ j,B j=>b i.1 i.2))
    (hsep : ∀ q j i,g q≠b j i)
    (μ : I→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (A : Set (P→ℝ)) (hA : MeasurableSet A)
    (E : (j : J)→Set ((P→ℝ)×(B j→ℝ))) (hE : ∀ j,MeasurableSet (E j)) :
    (Measure.pi μ)
      {x | (fun q=>x (g q))∈A ∧
        ∀ j,((fun q=> x (g q)),(fun i=>x (b j i)))∈E j} =
    ∫⁻ y in A, ∏ j,(Measure.pi fun i=>μ (b j i)) (Prod.mk y ⁻¹' E j)
      ∂(Measure.pi fun q=>μ (g q)) := by
  let F : Set ((P→ℝ)×((j : J)→B j→ℝ)) :=
    {x | x.1∈A ∧ ∀ j,(x.1,x.2 j)∈E j}
  have hF : MeasurableSet F := by
    change MeasurableSet ((Prod.fst ⁻¹' A) ∩
      {x : (P→ℝ)×((j : J)→B j→ℝ) | ∀ j,(x.1,x.2 j)∈E j})
    refine (hA.preimage measurable_fst).inter ?_
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun j=>(hE j).preimage
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have h := degree_gate_independent_subtape g b hg hb hsep μ
  change (Measure.pi μ) (degreeGateIndependentSubTape g b ⁻¹' F)=_
  rw [h.measure_preimage hF.nullMeasurableSet]
  exact degree_gate_path_off_blocks_fubini _ _ A hA E hE

/-- Conditions use the actual finite scan and tagged raw addresses.
Define the complete off roster to include the two marked terminal
cones. Freshness never identifies their physically equal labels
with each other's formal address. -/
theorem off_fresh_actual_marked_cones_fubini
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)] (m n : DegreeGateWordOffer)
    (Pos O : Finset DegreeGateWordOffer)
    (hP : Pos⊆degreeGateDirectRoster T d e p) (hO : O⊆degreeGateDirectRoster T d e p)
    (hDis : ∀ u∈O,∀ v∈O,u≠v→Disjoint {z | DegreeGateClockCone u z} {z | DegreeGateClockCone v z})
    (hAvoid : ∀ u∈O,∀ v∈Pos,¬DegreeGateClockCone u v)
    (A : Set (↥Pos→ℝ)) (hA : MeasurableSet A)
    (time : ↥O→(↥Pos→ℝ)→ℝ) (hTime : ∀ o,Measurable (time o)) :
    let G := degreeGateDirectRoster T d e p
    let B (o : ↥O) := {z : ↥G // DegreeGateClockCone o.1 z.1}
    let C (o : ↥O) := fun z : B o=>z.1.1
    let μ (z : ↥G) := degreeGateMarkedClock τ a m n z.1
    let g (q : ↥Pos) : ↥G := ⟨q.1,hP q.2⟩
    let F (o : ↥O) (y : ↥Pos→ℝ) :=
      (Measure.pi fun z : B o=>μ z.1)
        {x | degreeGateFiniteConeFailure T d e (degreeGateRestrictedTapeExtend (C o) x)
          (time o y) o.1}
    (Measure.pi μ)
      {x | (fun q=>x (g q))∈A ∧ ∀ o : ↥O,
        degreeGateFiniteConeFailure T d e (degreeGateDirectTapeExtend T d e p x)
          (time o (fun q=>x (g q))) o.1} =
      ∫⁻ y in A,∏ o,F o y ∂(Measure.pi fun q=>μ (g q)) := by
  intro G B C μ g F
  let b (o : ↥O) : B o→↥G := Subtype.val
  have hg : Function.Injective g := fun _ _ h=>Subtype.ext (congrArg (Subtype.val : ↥G→DegreeGateWordOffer) h)
  have hb : Function.Injective (fun i : Σ o,B o=>b i.1 i.2) := by
    rintro ⟨u,x⟩ ⟨v,y⟩ h
    change x.1=y.1 at h
    have hV := congrArg (Subtype.val : ↥G→DegreeGateWordOffer) h
    have hU : u=v := by
      apply Subtype.ext
      by_cases hne : u.val = v.val
      · exact hne
      · exact False.elim (Set.disjoint_left.mp (hDis _ u.2 _ v.2 hne) x.2 (hV.symm ▸ y.2))
    subst v
    exact congrArg (Sigma.mk u) (Subtype.ext h)
  have hSep (q : ↥Pos) (o : ↥O) (z : B o) : g q≠b o z := by
    intro h
    have H := congrArg (Subtype.val : ↥G→DegreeGateWordOffer) h
    exact hAvoid _ o.2 _ q.2 (H.symm ▸ z.2)
  let E (o : ↥O) : Set ((↥Pos→ℝ)×(B o→ℝ)) :=
    {z | degreeGateFiniteConeFailure T d e (degreeGateRestrictedTapeExtend (C o) z.2)
      (time o z.1) o.1}
  have hE (o : ↥O) : MeasurableSet (E o) :=
    degree_gate_branch_measurable T (d-o.1.1.length-1) (degreeGateWordEnd e o.1.1)
      _ _ o.1.2 ((hTime o).comp measurable_fst)
      (fun z=>(degree_gate_restricted_tape_measurable (C o)
        (degreeGatePrependCandidate o.1.1 z)).comp measurable_snd)
  have hSet : {x | (fun q=>x (g q))∈A ∧ ∀ o : ↥O,
      degreeGateFiniteConeFailure T d e (degreeGateDirectTapeExtend T d e p x)
        (time o (fun q=>x (g q))) o.1} =
    {x | (fun q=>x (g q))∈A ∧ ∀ o : ↥O,((fun q=>x (g q)),(fun j=>x (b o j)))∈E o} := by
    ext x
    change ((fun q=>x (g q))∈A ∧ ∀ o : ↥O,_) ↔ _
    apply and_congr Iff.rfl (forall_congr' (fun o=>?_))
    change degreeGateFiniteConeFailure T d e (degreeGateDirectTapeExtend T d e p x) _ o.1 ↔
      degreeGateFiniteConeFailure T d e
        (degreeGateRestrictedTapeExtend (C o) (fun j=>x (b o j))) _ o.1
    apply degree_gate_finite_cone_failure_congr T d e p _ _ _ _ (hO o.2)
    intro z hz hZ
    let j : B o := ⟨⟨z,hz⟩,hZ⟩
    have hC : C o j=z := rfl
    have hInj : Function.Injective (C o) := Subtype.val_injective.comp Subtype.val_injective
    rw [←hC,degreeGateRestrictedTapeExtend,hInj.extend_apply]
    simp [degreeGateDirectTapeExtend,C,j,b,hz]
  rw [hSet,off_fresh_occurrence_blocks_fubini g b hg hb hSep μ A hA E hE]
  rfl

#print axioms off_fresh_actual_marked_cones_fubini
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
