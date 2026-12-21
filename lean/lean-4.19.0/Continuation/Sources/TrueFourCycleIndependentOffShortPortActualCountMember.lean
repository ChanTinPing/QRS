module

public import TrueFourCycleIndependentOffShortActualLocalRerootRosterPrice
public import TrueFourCycleIndependentOffShortActualAdmittedFibreEquiv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Count a re-rooted port in the strict local marked-sector roster.
Retain both exit words and the entire real marked offer. The
phase-local depth may be increased to the common depth. -/
theorem off_short_port_mem_combined_count
    (N d a b : ℕ) (G : Graph) (f : Edge) (σ τ : Offer)
    (j j' : Edge) (U V : DegreeGateWord)
    (hf : f ∈ (physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (hu : U.length=a) (hv : V.length=b)
    (hOK₁ : DegreeGateWordOfferOK (liveProposals (physicalCompleteOffers N) G)
      f d ((σ,j)::U) τ)
    (hOK₂ : DegreeGateWordOfferOK (liveProposals (physicalCompleteOffers N) G)
      f d ((σ,j')::V) τ)
    (hDifferent : ((σ,j)::U) ≠ ((σ,j')::V))
    (hNoSecond : ¬DegreeGateSharedIndex ((σ,j)::U) ((σ,j')::V) 1) :
    (f,(((σ,j)::U),((σ,j')::V)),τ) ∈
      degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G := by
  unfold degreeGateNativeMarkedSector
  apply Finset.mem_biUnion.mpr
  refine ⟨f,hf,?_⟩
  apply Finset.mem_image.mpr
  refine ⟨(((σ,j)::U,τ),((σ,j')::V,τ)),?_,rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_,rfl,?_,?_,?_⟩
  · exact (degree_gate_direct_roster_spec _ _ _ _ _ _).mpr hOK₁
  · exact (degree_gate_direct_roster_spec _ _ _ _ _ _).mpr hOK₂
  · exact fun he=>hDifferent (congrArg Prod.fst he)
  · simp [hu]
  · simp [hv]
  · intro i
    constructor
    · intro hs
      by_contra! hn
      rcases eq_or_lt_of_le hn with h|h
      · exact hNoSecond (h.symm ▸ hs)
      · exact hNoSecond (degree_gate_shared_index_mono _ _ 1 i h hs)
    · intro hi
      have he : i=0 := by omega
      subst i
      exact ⟨by simp,by simp,rfl⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy