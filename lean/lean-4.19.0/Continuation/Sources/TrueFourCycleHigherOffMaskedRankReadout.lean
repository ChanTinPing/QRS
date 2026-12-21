module

public import TrueFourCycleHigherOffRankCenteredReadout
public import TrueFourCycleHigherOffNativePaidCell
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open MeasureTheory Finset
open scoped BigOperators Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- Delete types and project the continuous clock coordinates before
forming the joint centered moment. This uses the literal masked
suffix, not a product approximation on the four rim bits. -/
theorem higher_off_masked_clock_centered_rank_exact {n : ℕ}
    (T : Finset Offer) (g : Graph) (a b c d : Fin n) (active : Finset (Fin 4)) :
    let os := suffixCatalog T g
    let keep := fun U=> !nativeRimInternal a b c d U
    let K := (os.filter keep).toFinset
    let D := suffixLaw T g
    let x := nativeRimOffReadout T g a b c d
    let rim := nativeRimEdges a b c d
    (∫ y : K→ℝ, (∏ i∈active,
        (offSurvival K.toList (rosterClock K y) g (rim i) 1-
          suffixMarginal D x i)) ∂(PriorityClockLaw.clockMeasure clockMeasure)) =
      suffixCenteredMoment D x active := by
  intro os keep K D x rim
  let inc : K↪OfferType os :=
      ⟨fun u=>⟨u.val,List.mem_toFinset.mpr
        (List.mem_filter.mp (List.mem_toFinset.mp u.property)).1⟩,
        fun _ _ h=>Subtype.ext (congrArg (fun y : OfferType os=>y.val) h)⟩
  let f (y : K→ℝ) := ∏ i∈active,
    (offSurvival K.toList (rosterClock K y) g (rim i) 1-suffixMarginal D x i)
  have hf : Measurable f := by
    unfold f
    exact Finset.measurable_prod _ (fun i _ =>
      (measurable_offSurvival_array K g (rim i) 1).sub measurable_const)
  have hM := clock_marginal_embedding clockMeasure inc
  change (∫ y,f y ∂(PriorityClockLaw.clockMeasure clockMeasure))=_
  rw [←hM.map_eq,integral_map_of_stronglyMeasurable hM.measurable hf.stronglyMeasurable]
  have hClock := higher_off_raw_clock_exact_centered_rim T g a b c d active
  have hF (w : OfferType os→ℝ) :
      f (fun o=>w (inc o)) = ∏ i∈active,
        (bit (decide (rim i∈(scan g (openedOrder K.toList
          (rosterClock K (fun o=>w (inc o))) 1)).1)) - suffixMarginal D x i) := by
    unfold f
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : rim i∈(scan g (openedOrder K.toList
      (rosterClock K (fun o=>w (inc o))) 1)).1 <;>
      simp [offSurvival,pind,bit,hi]
  calc
    _ = ∫ w : OfferType os→ℝ, ∏ i∈active,
          (bit (decide (rim i∈(scan g (openedOrder K.toList
            (rosterClock K (fun o=>w (inc o))) 1)).1)) - suffixMarginal D x i)
          ∂(PriorityClockLaw.clockMeasure clockMeasure) :=
        integral_congr_ae (Filter.Eventually.of_forall hF)
    _ = _ := hClock

theorem higher_off_native_roster_eq_rank_filter {n : ℕ}
    (T : Finset Offer) (g : Graph) (a b c d : Fin n) :
    higherOffNativeRoster T g ({a.val,b.val,c.val,d.val}:Finset ℕ) =
      (suffixCatalog T g).filter (fun U=> !nativeRimInternal a b c d U) := by
  unfold higherOffNativeRoster trimOffers
  apply List.filter_congr
  intro U hU
  have hLive : U∈liveProposals T g := by simpa [suffixCatalog] using hU
  have hT := (Finset.mem_filter.mp hLive).1
  by_cases h : faceVerts U⊆({a.val,b.val,c.val,d.val}:Finset ℕ)
  · simp [higherOffInternalMask,nativeRimInternal,h,hT]
  · simp [higherOffInternalMask,nativeRimInternal,h,hT]

#print axioms higher_off_native_roster_eq_rank_filter
#print axioms higher_off_masked_clock_centered_rank_exact
end
end JSP960.TrueFourCycle
