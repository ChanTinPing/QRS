module

public import TrueFourCycleIndependentOffShortActualOrientationComplete
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem off_short_original_admission_swap
    (T : Finset Offer) (e : Edge) (d k : ℕ) (τ : Offer) (W V : DegreeGateWord) :
    offShortOriginalAdmitted T e d k τ W V ↔ offShortOriginalAdmitted T e d k τ V W := by
  have h (X Y : DegreeGateWord) (i : ℕ) :
      DegreeGateSharedIndex X Y i→DegreeGateSharedIndex Y X i := by
    rintro ⟨hx,hy,he⟩
    exact ⟨hy,hx,he.symm⟩
  constructor
  · rintro ⟨hW,hV,hS⟩
    exact ⟨hV,hW,fun i=>⟨fun hs=>(hS i).mp (h _ _ _ hs),fun hi=>h _ _ _ ((hS i).mpr hi)⟩⟩
  · rintro ⟨hV,hW,hS⟩
    exact ⟨hW,hV,fun i=>⟨fun hs=>(hS i).mp (h _ _ _ hs),fun hi=>h _ _ _ ((hS i).mpr hi)⟩⟩

/-- Swapping native marks cannot change the zero-defect test: the
same two physical footprints are unioned and the common length is
unchanged. This does not assume a symmetry of the independently
selected canonical proof witnesses. -/
theorem off_short_actual_table_zero_swap
    (N d k : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (W V : DegreeGateWord)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (hA : offShortOriginalAdmitted (liveProposals (physicalCompleteOffers N) G) e.val d k τ W V)
    (hne : W≠V) :
    (offShortActualFootprintTable N d k G base τ e hSort W V).fullZero ↔
      (offShortActualFootprintTable N d k G base τ e hSort V W).fullZero := by
  have hA' := (off_short_original_admission_swap _ _ _ _ _ _ _).mp hA
  rw [off_short_actual_zero_table_iff_raw_card N d k G base τ e hSort W V he hA hne,
    off_short_actual_zero_table_iff_raw_card N d k G base τ e hSort V W he hA' hne.symm]
  have hU : offNativePairFootprint e.val W V=offNativePairFootprint e.val V W := by
    simp only [offNativePairFootprint,Finset.union_assoc]
    rw [Finset.union_comm (offRawFaceVerts W) (offRawFaceVerts V)]
  obtain ⟨hW,hV,_⟩ := (hA.2.2 k).mpr (by omega)
  rw [hU]
  omega

theorem off_short_native_window_swap (B L J k : ℕ) (W V : DegreeGateWord) :
    OffShortInjectiveNativeWindow B L J k W V ↔
      OffShortInjectiveNativeWindow B L J k V W := by
  unfold OffShortInjectiveNativeWindow
  omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
