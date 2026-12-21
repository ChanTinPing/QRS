module

public import TrueFourCycleHigherOffOnLowReplay
public import TrueFourCycleHigherOffActualGateMeasurable
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.FirstRead JSP960.BookSingleSurvival.Continuous JSP960.BookPrivateCavity
open JSP960.CodegreeMomentAssembly MeasureTheory Finset Set
open scoped Classical ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- Apply the on-low involution to exactly the original masked suffix score,
including the independent full marginal replicas, and charge no mass for
the time-one boundary. The five selector fields are deterministic, not
assumed clock probability estimates. -/
theorem higher_off_native_rank_cell_debt {n s : ℕ}
    (T : Finset Offer) (g : Graph) (a b c d : Fin n) (S : Finset (Fin 4))
    (label : Fin s ≃ S) :
    let K := ((suffixCatalog T g).filter (fun U=> !nativeRimInternal a b c d U)).toFinset
    let I := K×Fin (s+1)
    let f (z : I→ℝ) := ∏ i : Fin s,
      (offSurvival K.toList (rosterClock K (fun o=>z (o,0))) g (nativeRimEdges a b c d (label i).val) 1 -
       offSurvival K.toList (rosterClock K (fun o=>z (o,i.succ))) g (nativeRimEdges a b c d (label i).val) 1)
    ∀ (G E : Set (I→ℝ)), MeasurableSet G → MeasurableSet E →
    let low : Set (I→ℝ) := {z | z∈G ∧ (∀ j,z j<1) ∧ z∉E}
    ∀ p : (I→ℝ)→Equiv.Perm I,
      (∀ e,MeasurableSet {z | p z=e}) →
      (∀ z∈low,Function.Involutive (p z)) →
      (∀ z∈low,readPerm (p z) z∈low) →
      (∀ z∈low,p (readPerm (p z) z)=p z) →
      (∀ z∈low,f (readPerm (p z) z)=-f z) →
    |suffixCenteredMoment (suffixLaw T g) (nativeRimOffReadout T g a b c d) S|
      ≤ ((PriorityClockLaw.clockMeasure clockMeasure) Gᶜ).toReal+
        ((PriorityClockLaw.clockMeasure clockMeasure) E).toReal := by
  classical
  intro K I f G E hG hE low p hp hi hk hr hs
  let μ : Measure (I→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let U : Set (I→ℝ) := {z | ∀ j,z j<1}
  have hU : MeasurableSet U := by
    unfold U
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter (fun j => measurableSet_lt (measurable_pi_apply j) measurable_const)
  have hZero : μ Uᶜ=0 := by
    have h := higher_off_clock_lt_one_ae (I:=I)
    rw [ae_iff] at h
    exact h
  have hBad : μ (Gᶜ∪Uᶜ)=μ Gᶜ :=
    le_antisymm ((measure_union_le _ _).trans_eq (by rw [hZero,add_zero]))
      (measure_mono subset_union_left)
  have hLow : MeasurableSet low := (hG.inter (hU.inter hE.compl))
  have hCover : lowᶜ⊆(Gᶜ∪Uᶜ)∪E := by
    intro z hz
    by_contra hn
    apply hz
    simp only [Set.mem_union,Set.mem_compl_iff,not_or,not_not] at hn
    exact ⟨hn.1.1,hn.1.2,hn.2⟩
  have hRank := (higher_off_typed_actual_rank_centered_moment T g a b c d S label).symm
  have hMeas : Measurable f := by
    unfold f
    apply Finset.measurable_prod
    intro i _
    exact ((measurable_offSurvival_array K g _ 1).comp
      (measurable_pi_lambda _ (fun o => measurable_pi_apply (o,0)))).sub
      ((measurable_offSurvival_array K g _ 1).comp
        (measurable_pi_lambda _ (fun o => measurable_pi_apply (o,i.succ))))
  have hAbs (z : I→ℝ) : |f z|≤1 := by
    unfold f
    rw [Finset.abs_prod]
    apply Finset.prod_le_one
    · intro i _
      positivity
    · intro i _
      unfold offSurvival pind
      split <;> split <;> norm_num
  have hInt : Integrable f μ :=
    (integrable_const (μ:=μ) (1:ℝ)).mono' hMeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z=>by simpa [Real.norm_eq_abs] using hAbs z))
  have hDebt := higher_off_rank_cell_of_on_low_replay clockMeasure (suffixLaw T g)
    (nativeRimOffReadout T g a b c d) S f hRank hInt hAbs low (Gᶜ∪Uᶜ) E
    hLow hCover p hp hi hk hr hs
  change _ ≤ (μ (Gᶜ∪Uᶜ)).toReal+(μ E).toReal at hDebt
  rw [hBad] at hDebt
  exact hDebt

#print axioms higher_off_native_rank_cell_debt
end
end JSP960.TrueFourCycle
