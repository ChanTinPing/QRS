module

public import TrueFourCycleIndependentOffFreshLongForkEntry
public import TrueFourCycleIndependentOffFreshReversePairRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Exact shared cut after constructing both real branches.
A common last candidate can have two different child spokes; in
that case component prefixes at the next slot differ, even though
the previous scalar clock is still shared once. -/
theorem off_fresh_exact_shared_cut_of_first_separation
    (V W : DegreeGateWord) (k : ℕ)
    (hPrefix : ∀ i<k,DegreeGateSharedIndex V W i)
    (hSep : V.take k≠W.take k ∨
      (∀ (i : Fin V.length) (j : Fin W.length), i.1=k → j.1=k →
        (degreeGateAncestorAt V i).2≠(degreeGateAncestorAt W j).2)) :
    ∀ i,DegreeGateSharedIndex V W i ↔ i<k := by
  have hAt : ¬DegreeGateSharedIndex V W k := by
    rintro ⟨hV,hW,hEq⟩
    rcases hSep with h|h
    · exact h (congrArg Prod.fst hEq)
    · exact h ⟨k,hV⟩ ⟨k,hW⟩ rfl rfl (congrArg Prod.snd hEq)
  intro i
  refine ⟨?_,hPrefix i⟩
  intro hi
  by_contra hn
  rcases (le_of_not_gt hn).eq_or_lt with he|he
  · exact hAt (he.symm ▸ hi)
  · exact hAt (degree_gate_shared_index_mono V W k i he hi)

/-- Attach the two independently rebuilt live marked words to one
canonical joined-support atlas. There is only one original marked
object and one shared-cut witness, regardless of which terminal
strand obtained its last required bit first. -/
theorem off_fresh_native_admit_two_rebuilt_arms
    (N d l r k : ℕ) (G : Graph) (e : Edge) (V W : DegreeGateWord) (τ : Offer)
    (host : e∈(physicalCompleteGraph N).toFinset) (live : e∈G)
    (hV : (V,τ)∈degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) d e none)
    (hW : (W,τ)∈degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) d e none)
    (hDifferent : V≠W) (hLV : V.length=l) (hLW : W.length=r)
    (hPrefix : ∀ i<k,DegreeGateSharedIndex V W i)
    (hSep : V.take k≠W.take k ∨
      (∀ (i : Fin V.length) (j : Fin W.length), i.1=k → j.1=k →
        (degreeGateAncestorAt V i).2≠(degreeGateAncestorAt W j).2))
    (hAtlas : OffFreshNativeObjectGeometry (liveProposals (physicalCompleteOffers N) G)
      (e,(V,W),τ)) :
    (e,(V,W),τ)∈offFreshNativeMarkedSector N d l r k G :=
  off_fresh_reverse_pair_mem_native_sector N d l r k G e V W τ host live hV hW
    hDifferent hLV hLW (off_fresh_exact_shared_cut_of_first_separation V W k hPrefix hSep) hAtlas

#print axioms off_fresh_exact_shared_cut_of_first_separation
#print axioms off_fresh_native_admit_two_rebuilt_arms
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
