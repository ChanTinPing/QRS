module

public import TrueFourCycleLongInjectiveFullZeroPositiveCells
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The positive short branch is the existing one-orientation short
bank at total bound 2d, not the ordered/Sigma width relaxation. -/
theorem longInjective_original_positive_short_bank_exact
    (N d L : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (hτ : τ∈liveProposals (physicalCompleteOffers N) G)
    (z : DegreeGateHostMarkedObject) (hz : z∈longInjectiveOriginalRootMarkBank N d G e.val τ) :
    z∈longInjectiveZeroCellSet L (longInjectiveOriginalFullZeroBank N d G base e.val τ he) .positiveShort ↔
      z∈longInjectiveActualOrientedRootSet N d 0 L (2*d) G base e hS := by
  rw [longInjective_original_positive_short_exact N d L G base τ e hS he z hz]
  have hKeys : z.1=e.val ∧ z.2.2=τ := by
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact ⟨rfl,rfl⟩
  constructor
  · rintro ⟨k,hA,hNN,hZero,hL,hR⟩
    obtain ⟨hCutL,hCutR,_⟩ := (hA.2.2 k).mpr (by omega)
    have hW := hA.1.2.1
    have hV := hA.2.1.2.1
    have hCt := longInjective_native_positive_length N d k G z
      (by simpa only [hKeys.1,hKeys.2] using hA)
    have hN : degreeGateNativePositiveCount N d G z≤2*d := by omega
    have hWin : OffShortInjectiveNativeWindow 0 L (2*d) k z.2.1.1 z.2.1.2 := by
      exact ⟨Nat.zero_le _,hL,hR,by omega⟩
    have hk : k∈range (2*d+1) := mem_range.mpr (by omega)
    exact mem_biUnion.mpr ⟨τ,hτ,mem_biUnion.mpr ⟨k,hk,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hz,hN⟩,hA,hWin,hNN.1,hNN.2,hZero⟩⟩⟩
  · intro hz'
    obtain ⟨σ,_,hσ⟩ := mem_biUnion.mp hz'
    obtain ⟨k,_,hK⟩ := mem_biUnion.mp hσ
    obtain ⟨hm,hA,hWin,hNN₁,hNN₂,hZero⟩ := mem_filter.mp hK
    have hσ := (degree_gate_mark_object_keys N d (2*d) G e.val σ z hm).2.symm.trans hKeys.2
    subst σ
    exact ⟨k,hA,⟨hNN₁,hNN₂⟩,hZero,hWin.2.1,hWin.2.2.1⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
