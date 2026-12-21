module

public import RemovalTerminalLawEarlyTrackingBFLRoleBase
public import RemovalTerminalLawEarlyTrackingBFLRoleInterior
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity
open scoped BigOperators

theorem bflRole_complete_candidates
    {N : ℕ} (s : LadderState) (g : Graph) (f : Fin (s.last+1)→Fin N) (v : Option ℕ)
    (hv : ∀ x∈v,x<s.last) (hG : ∀ a b : Fin N, a≠b → canonicalEdge a.val b.val∈g) :
    forwardCandidates f (ladderForwardCandidates s v g f) =
      Finset.univ \ Finset.univ.image f := by
  classical
  have hAvoid (a : Fin N) (ha : a∉Finset.univ.image f) (i : Fin (s.last+1)) :
    f i ≠ a := fun h => ha (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
  ext a
  simp only [forwardCandidates,Finset.mem_sdiff,Finset.mem_univ,true_and]
  refine ⟨And.right,fun ha => ⟨?_,ha⟩⟩
  cases v with
  | none =>
    rw [ladderForwardCandidates_none]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hG _ _ (hAvoid a ha _)⟩
  | some z =>
    have hz : z<s.last := hv z (by simp)
    rw [ladderForwardCandidates_some s g f z hz]
    refine Finset.mem_inter.mpr ⟨?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hG _ _ (hAvoid a ha _)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hG _ _ (hAvoid a ha _)⟩

theorem bflRole_complete_append_exact
    {N : ℕ} (s : LadderState) (g : Graph) (v : Option ℕ) (a b : Fin N)
    (hs : LadderGood s) (hv : ∀ x∈v,x<s.last)
    (hG : ∀ i j : Fin N, i≠j → canonicalEdge i.val j.val∈g) :
    (ladderLiveRoster (ladderAppend s v)
      (by have := hs.1; change 1≤s.last+1; omega) N a b g).card =
      (ladderLiveRoster s hs.1 N a b g).card*(N-(s.last+1)) := by
  classical
  rw [ladderAppend_roster_fiber_sum s v hs hv N a b g]
  let R := ladderLiveRoster s hs.1 N a b g
  change ∑ f∈R,(ladderAppendFiber s v hs.1 N a b g f).card=R.card*(N-(s.last+1))
  have hf' (f : Fin (s.last+1)→Fin N) (hf : f∈R) :
      (ladderAppendFiber s v hs.1 N a b g f).card=N-(s.last+1) := by
    rw [ladderAppendFiber_card s v hs hv N a b g f hf,bflRole_complete_candidates s g f v hv hG,
      Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have hin := ((bflRootedCopies_mem_iff s hs.1 N a b g f).mp hf).1
    rw [Finset.card_image_of_injective _ hin]
    simp
  exact (Finset.sum_congr rfl hf').trans (by simp)

end JSP960.RemovalTerminalLaw
