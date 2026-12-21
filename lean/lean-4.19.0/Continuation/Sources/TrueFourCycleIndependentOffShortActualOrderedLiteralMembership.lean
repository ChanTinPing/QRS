module

public import TrueFourCycleIndependentOffShortOriginalNonnestedPortEquiv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- The fully ordered raw pair is in the literal original retained
cell, or its swap, with all window and nonnested conditions intact. -/
theorem off_short_ordered_admitted_is_literal_or_swap
    (N d k B L J : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (W V : DegreeGateWord)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (hA : offShortOriginalAdmitted (liveProposals (physicalCompleteOffers N) G) e.val d k τ W V)
    (hWindow : OffShortInjectiveNativeWindow B L J k W V)
    (hNe : W≠V) (hNN : offShortTrueNonnested τ W V)
    (hZero : (offShortActualFootprintTable N d k G base τ e hSort W V).fullZero) :
    let A := offShortActualOneOrientedCell N d k B L J G base τ e hSort
    (e.val,(W,V),τ)∈A∪A.map offNativeSwapMarks.toEmbedding := by
  intro A
  rcases off_short_physical_list_orientation_complete N d k J G e.val τ W V hA hNe hWindow.2.2.2 with h|h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨h,hA,hWindow,hNN.1,hNN.2,hZero⟩)
  · apply Finset.mem_union_right
    refine Finset.mem_map.mpr ⟨(e.val,(V,W),τ),?_ ,rfl⟩
    exact Finset.mem_filter.mpr ⟨h,
      (off_short_original_admission_swap _ _ _ _ _ _ _).mp hA,
      (off_short_native_window_swap B L J k W V).mp hWindow,hNN.2,hNN.1,
      (off_short_actual_table_zero_swap N d k G base τ e hSort W V he hA hNe).mp hZero⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
