module

public import TrueFourCycleLongInjectiveActualOrdinaryNative
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The unwindowed one-orientation positive-common-history long
predicate on the original active mark pair. The prior common history
may have length k=0; the common birth is still present at index k. -/
def longInjectiveNativeOrdinaryRaw
    (N d L : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2) (z : DegreeGateHostMarkedObject) : Prop :=
  ∃ k,
    offShortOriginalAdmitted (liveProposals (physicalCompleteOffers N) G)
      e.val d k τ z.2.1.1 z.2.1.2 ∧
    ¬DegreeGateClockCone (z.2.1.1,τ) (z.2.1.2,τ) ∧
    ¬DegreeGateClockCone (z.2.1.2,τ) (z.2.1.1,τ) ∧
    (offShortActualFootprintTable N d k G base τ e hS z.2.1.1 z.2.1.2).fullZero ∧
    (k+1+L<z.2.1.1.length ∨ k+1+L<z.2.1.2.length)

theorem longInjective_native_ordinary_membership
    (N d L : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hτ : τ∈liveProposals (physicalCompleteOffers N) G)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈((degreeGatePhysicalRootMarks N d G e.val τ).map
      (fun z=>((e.val,(z.1.1.1,z.2.1.1.1),τ):DegreeGateHostMarkedObject))).toFinset) :
    z∈longInjectiveActualSelectedRootRoster N d 0 L (2*d) G base ↔
      longInjectiveNativeOrdinaryRaw N d L G base τ e hS z := by
  classical
  let T := liveProposals (physicalCompleteOffers N) G
  have he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
    mem_filter.mpr ⟨hComp e.property,List.mem_toFinset.mp e.property⟩
  have hKeys : z.1=e.val ∧ z.2.2=τ := by
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact ⟨rfl,rfl⟩
  have hFilter : z∈longInjectiveActualSelectedRootRoster N d 0 L (2*d) G base ↔
      z∈longInjectiveActualOrientedLongRootSet N d 0 L (2*d) G base e hS := by
    rw [←longInjective_actual_selected_root_filter N d 0 L (2*d) G base e hComp hS]
    simp only [mem_filter,hKeys.1,and_true]
  rw [hFilter]
  constructor
  · intro h
    obtain ⟨hWide,hNot⟩ := mem_sdiff.mp h
    obtain ⟨σ,hσ,hW⟩ := mem_biUnion.mp hWide
    obtain ⟨k,hk,hO⟩ := mem_biUnion.mp hW
    obtain ⟨hMark,hA,hWin,hL,hR,hZ⟩ := mem_filter.mp hO
    have hs : σ=τ := (degree_gate_mark_object_keys N d (2*d) G e.val σ z hMark).2.symm.trans hKeys.2
    subst σ
    refine ⟨k,hA,hL,hR,hZ,?_⟩
    by_contra H
    push_neg at H
    have hWin' : OffShortInjectiveNativeWindow 0 L (2*d) k z.2.1.1 z.2.1.2 := by
      unfold OffShortInjectiveNativeWindow at *
      exact ⟨hWin.1,H.1,H.2,hWin.2.2.2⟩
    exact hNot (mem_biUnion.mpr ⟨τ,hτ,mem_biUnion.mpr ⟨k,hk,
      mem_filter.mpr ⟨hMark,hA,hWin',hL,hR,hZ⟩⟩⟩)
  · intro H
    obtain ⟨k,hA,hL,hR,hZ,hOut⟩ := H
    have hCut := (hA.2.2 k).mpr (by omega)
    have hW := hA.1.2.1
    have hV := hA.2.1.2.1
    have hCt := longInjective_native_positive_length N d k G z
      (by simpa only [hKeys.1,hKeys.2] using hA)
    have hN : degreeGateNativePositiveCount N d G z≤2*d := by omega
    have hWin : OffShortInjectiveNativeWindow 0 (2*d) (2*d) k z.2.1.1 z.2.1.2 := by
      unfold OffShortInjectiveNativeWindow
      exact ⟨Nat.zero_le _,by omega,by omega,by omega⟩
    have hk : k∈range (2*d+1) := by
      have h := hCut.1
      exact mem_range.mpr (by omega)
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨τ,hτ,mem_biUnion.mpr ⟨k,hk,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hz,hN⟩,hA,hWin,hL,hR,hZ⟩⟩⟩,?_⟩
    intro hShort
    obtain ⟨σ,hσ,hS⟩ := mem_biUnion.mp hShort
    obtain ⟨l,hl,hO⟩ := mem_biUnion.mp hS
    obtain ⟨hMark,hNAd,hNWin,hE⟩ := mem_filter.mp hO
    have A := (hA.2.2 k).symm.trans (hNAd.2.2 k)
    have B := (hA.2.2 l).symm.trans (hNAd.2.2 l)
    have hkl : k=l := by have h₁ := A.mp (by omega); have h₂ := B.mpr (by omega); omega
    subst l
    unfold OffShortInjectiveNativeWindow at hNWin
    rcases hOut with h|h
    · exact (not_lt_of_ge hNWin.2.1) h
    · exact (not_lt_of_ge hNWin.2.2.1) h
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
