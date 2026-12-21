module

public import TrueFourCycleHigherOffTypedReplicaProduct
public import TrueFourCycleHigherOffMaskedRankReadout
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open MeasureTheory Finset
open scoped BigOperators Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- Shared tape slot zero, and exactly one independent full tape per
live active root. The target is the native original suffix rank
centered moment, not a pointwise independent-edge substitution. -/
theorem higher_off_typed_actual_rank_centered_moment {n s : ℕ}
    (T : Finset Offer) (g : Graph) (a b c d : Fin n) (S : Finset (Fin 4))
    (label : Fin s ≃ S) :
    let os := suffixCatalog T g
    let keep := fun U => !nativeRimInternal a b c d U
    let K := (os.filter keep).toFinset
    let rim := nativeRimEdges a b c d
    let f (i : Fin s) (z : K→ℝ) :=
      offSurvival K.toList (rosterClock K z) g (rim (label i).val) 1
    (∫ z : K×Fin (s+1)→ℝ, (∏ i,
      (f i (fun o=>z (o,0))-f i (fun o=>z (o,i.succ))))
      ∂(PriorityClockLaw.clockMeasure clockMeasure)) =
    suffixCenteredMoment (suffixLaw T g) (nativeRimOffReadout T g a b c d) S := by
  intro os keep K rim f
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hf (i) : Measurable (f i) := measurable_offSurvival_array K g _ 1
  have h01 (i z) : 0≤f i z ∧ f i z≤1 := by
    unfold f offSurvival pind
    split <;> norm_num
  rw [higher_off_bounded_typed_replica_integral s clockMeasure f hf h01]
  have hM (i : Fin s) : (∫ y,f i y ∂(PriorityClockLaw.clockMeasure clockMeasure)) =
      suffixMarginal (suffixLaw T g) (nativeRimOffReadout T g a b c d) (label i).val := by
    change rawResourceMarginal K g (rim (label i).val) 1=_
    exact raw_resource_marginal_original_filtered_rank T g keep (rim (label i).val)
  simp_rw [hM]
  have hReIndex (z : K→ℝ) :
      (∏ i,(f i z-suffixMarginal (suffixLaw T g)
        (nativeRimOffReadout T g a b c d) (label i).val)) =
      ∏ j∈S,(offSurvival K.toList (rosterClock K z) g (rim j) 1-
        suffixMarginal (suffixLaw T g) (nativeRimOffReadout T g a b c d) j) := by
    calc
      _ = ∏ i : S,(offSurvival K.toList (rosterClock K z) g (rim i.val) 1-
        suffixMarginal (suffixLaw T g) (nativeRimOffReadout T g a b c d) i.val) :=
        Fintype.prod_equiv label _ _ (fun _=>rfl)
      _ = _ := by
        rw [Finset.univ_eq_attach]
        exact Finset.prod_attach S (fun j : Fin 4 => offSurvival K.toList
          (rosterClock K z) g (rim j) 1-
          suffixMarginal (suffixLaw T g) (nativeRimOffReadout T g a b c d) j)
  simp_rw [hReIndex]
  exact higher_off_masked_clock_centered_rank_exact T g a b c d S

#print axioms higher_off_typed_actual_rank_centered_moment
end
end JSP960.TrueFourCycle
