module

public import TrueFourCycleIndependentOffFreshReverseArm
public import TrueFourCycleIndependentOffFreshNativeMarkedCellRelative
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Saturation target split at the exact native roster boundary. The
atlas condition is NOT inferred just from sharing a physical terminal
label: each physical mark must have its own formal address. -/
theorem off_fresh_reverse_pair_mem_native_sector
    (N d l r k : ℕ) (G : Graph) (e : Edge) (W₁ W₂ : DegreeGateWord) (τ : Offer)
    (host : e∈(physicalCompleteGraph N).toFinset) (live : e∈G)
    (h₁ : (W₁,τ)∈degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) d e none)
    (h₂ : (W₂,τ)∈degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) d e none)
    (different : W₁≠W₂) (l₁ : W₁.length=l) (l₂ : W₂.length=r)
    (common : ∀ i, DegreeGateSharedIndex W₁ W₂ i ↔ i<k)
    (atlas : OffFreshNativeObjectGeometry (liveProposals (physicalCompleteOffers N) G)
      (e,(W₁,W₂),τ)) :
    (e,(W₁,W₂),τ)∈offFreshNativeMarkedSector N d l r k G := by
  apply Finset.mem_filter.mpr
  refine ⟨?_,atlas⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨e,Finset.mem_filter.mpr ⟨host,live⟩,?_⟩
  apply Finset.mem_image.mpr
  refine ⟨((W₁,τ),(W₂,τ)),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁,h₂⟩,?_⟩,rfl⟩
  exact ⟨fun h => different (congrArg Prod.fst h),rfl,l₁,l₂,common⟩

#print axioms off_fresh_reverse_pair_mem_native_sector
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
