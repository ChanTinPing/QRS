module

public import TrueFourCycleIndependentOffShortActualOrderedLiteralMembership
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_short_actual_zero_table_nondiagnonal
    (N d k : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (W V : DegreeGateWord)
    (h : (offShortActualFootprintTable N d k G base τ e hSort W V).fullZero) :
    W≠V := by
  by_cases hz : (e.val,(W,V),τ)∈degreeGateNativeMarkedSector N d W.length V.length (k+1) G
  · obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨⟨m,n⟩,hm,he⟩ := Finset.mem_image.mp hf
    obtain ⟨_,hNe,hτ,_,_,_⟩ := Finset.mem_filter.mp hm
    intro hWV
    apply hNe
    refine Prod.ext ?_ hτ
    exact (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) he).trans
      (hWV.trans (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) he).symm)
  · rw [offShortActualFootprintTable,dite_eq_right hz] at h
    exact (off_short_rejected_footprint_not_zero e h).elim

/-- The reverse map first reads the actual physical keys, so the
native zero test is not applied to an unrelated root or gate. -/
theorem off_short_literal_cell_read_native_conditions
    (N d k B L J : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (z : DegreeGateHostMarkedObject)
    (hz : z∈offShortActualOneOrientedCell N d k B L J G base τ e hSort) :
    z.1=e.val ∧ z.2.2=τ ∧
    offShortOriginalAdmitted (liveProposals (physicalCompleteOffers N) G) e.val d k τ z.2.1.1 z.2.1.2 ∧
    OffShortInjectiveNativeWindow B L J k z.2.1.1 z.2.1.2 ∧
    z.2.1.1≠z.2.1.2 ∧ offShortTrueNonnested τ z.2.1.1 z.2.1.2 ∧
    (offShortActualFootprintTable N d k G base τ e hSort z.2.1.1 z.2.1.2).fullZero := by
  obtain ⟨hMem,hA,hWin,hNN₁,hNN₂,hZero⟩ := Finset.mem_filter.mp hz
  obtain ⟨hRoot,hτ⟩ := degree_gate_mark_object_keys N d J G e.val τ z hMem
  exact ⟨hRoot,hτ,hA,hWin,off_short_actual_zero_table_nondiagnonal N d k G base τ e hSort z.2.1.1 z.2.1.2 hZero,
    ⟨hNN₁,hNN₂⟩,hZero⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
