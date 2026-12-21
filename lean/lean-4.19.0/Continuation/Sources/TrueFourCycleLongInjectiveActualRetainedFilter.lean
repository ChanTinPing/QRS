module

public import TrueFourCycleLongInjectiveActualTimePartition
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Change only the true positive-count cutoff. A larger arm window
is allowed for an unrestricted wide bank, but the argument proves it
is irrelevant once its width already dominates the positive cutoff. -/
theorem longInjective_actual_oriented_root_window_filter
    (N d B L L' J J' : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hJJ : J≤J') (hLL : L≤L') (hArm : L=L' ∨ J≤L) :
    longInjectiveActualOrientedRootSet N d B L J G base e hS=
      (longInjectiveActualOrientedRootSet N d B L' J' G base e hS).filter
        (fun z=>degreeGateNativePositiveCount N d G z≤J) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨τ,hτ,hz⟩ := mem_biUnion.mp hz
    obtain ⟨k,hk,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hObj,hAdm,hWin,hRest⟩ := mem_filter.mp hz
    obtain ⟨hMarks,hSize⟩ := mem_filter.mp hObj
    have hWide : z∈degreeGatePhysicalShortMarkObjects N d J' G e.val τ :=
      mem_filter.mpr ⟨hMarks,hSize.trans hJJ⟩
    have hWin' : OffShortInjectiveNativeWindow B L' J' k z.2.1.1 z.2.1.2 := by
      unfold OffShortInjectiveNativeWindow at *
      exact ⟨hWin.1,by omega,by omega,hWin.2.2.2.trans (Nat.add_le_add_right hJJ (k+1))⟩
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨τ,hτ,mem_biUnion.mpr
      ⟨k,mem_range.mpr (by have := mem_range.mp hk; omega),
        mem_filter.mpr ⟨hWide,hAdm,hWin',hRest⟩⟩⟩,hSize⟩
  · intro hz
    obtain ⟨hz,hSmall⟩ := mem_filter.mp hz
    obtain ⟨τ,hτ,hz⟩ := mem_biUnion.mp hz
    obtain ⟨k,_,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hObj,hAdm,hWin,hRest⟩ := mem_filter.mp hz
    have hKeys := degree_gate_mark_object_keys N d J' G e.val τ z hObj
    have hCount := longInjective_native_positive_length N d k G z
      (by simpa only [hKeys.1,hKeys.2] using hAdm)
    obtain ⟨hSLeft,hSRight,_⟩ := (hAdm.2.2 k).mpr (by omega)
    have hBound : z.2.1.1.length+(z.2.1.2.length-(k+1))≤J := hCount ▸ hSmall
    have hNarrow : z∈degreeGatePhysicalShortMarkObjects N d J G e.val τ :=
      mem_filter.mpr ⟨(mem_filter.mp hObj).1,hSmall⟩
    have hWin' : OffShortInjectiveNativeWindow B L J k z.2.1.1 z.2.1.2 := by
      unfold OffShortInjectiveNativeWindow at *
      refine ⟨hWin.1,?_,?_,?_⟩
      · rcases hArm with h|h <;> omega
      · rcases hArm with h|h <;> omega
      · omega
    exact mem_biUnion.mpr ⟨τ,hτ,mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),
      mem_filter.mpr ⟨hNarrow,hAdm,hWin',hRest⟩⟩⟩

theorem longInjective_actual_long_root_window_filter
    (N d B L J J' : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2) (hJJ : J≤J') :
    longInjectiveActualOrientedLongRootSet N d B L J G base e hS=
      (longInjectiveActualOrientedLongRootSet N d B L J' G base e hS).filter
        (fun z=>degreeGateNativePositiveCount N d G z≤J) := by
  classical
  unfold longInjectiveActualOrientedLongRootSet
  rw [longInjective_actual_oriented_root_window_filter N d B J J' J J' G base e hS hJJ hJJ (Or.inr le_rfl),
    longInjective_actual_oriented_root_window_filter N d B L L J J' G base e hS hJJ le_rfl (Or.inl rfl)]
  ext z
  simp only [mem_sdiff,mem_filter]
  tauto

/-- Exact selector used for the middle and deep comparators:
the original wide bank, restricted to genuinely unretained positive
size. Positive mark count, not raw order depth, defines retention. -/
def longInjectiveActualComplementSelected
    (N d B L J : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject) : Prop :=
  z∈longInjectiveActualSelectedRootRoster N d B L (2*d) G base ∧
    J<degreeGateNativePositiveCount N d G z
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
