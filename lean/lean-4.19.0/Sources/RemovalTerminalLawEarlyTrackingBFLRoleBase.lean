module

public import RemovalTerminalLawEarlyTrackingBFLSignedTriangle
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity BookJointSurvival
open scoped BigOperators

def bflBaseMap {N : ℕ} (a b : Fin N) : Fin 2→Fin N := Fin.cases a (fun _ => b)

theorem bflBaseMap_injective {N : ℕ} (a b : Fin N) (h : a≠b) :
    Function.Injective (bflBaseMap a b) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (h hij).elim
  · exact (h hij.symm).elim
  · rfl

theorem bflRole_empty_exact {N : ℕ} (a b : Fin N) (h : a≠b) (g : Graph) :
    ladderLiveRoster emptyLadder (by decide) N a b g={bflBaseMap a b} := by
  classical
  ext f
  simp only [ladderLiveRoster,bflRootedCopies_mem_iff]
  constructor
  · rintro ⟨_,ha,hb,_⟩
    apply (Finset.mem_singleton (a := (show Fin (emptyLadder.last+1) → Fin N from bflBaseMap a b))).mpr
    funext i
    fin_cases i
    · exact ha
    · exact hb
  · intro hf
    have he : f = bflBaseMap a b :=
      (Finset.mem_singleton (a := (show Fin (emptyLadder.last+1) → Fin N from bflBaseMap a b))).mp hf
    subst f
    refine ⟨bflBaseMap_injective a b h,rfl,rfl,?_⟩
    simp [emptyLadder]

theorem bflRole_empty_count {N : ℕ} (a b : Fin N) (h : a≠b) (g : Graph) :
    bflRootedCopies emptyLadder (by decide) N a b g = 1 := by
  change (ladderLiveRoster emptyLadder (by decide) N a b g).card=_
  rw [bflRole_empty_exact a b h g]
  exact Finset.card_singleton (show Fin (emptyLadder.last+1) → Fin N from bflBaseMap a b)

theorem bflBaseMap_images {N : ℕ} (a b : Fin N) :
    Finset.univ.image (bflBaseMap a b) = {a,b} := by
  classical
  ext v
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

theorem bflRole_one_count {N : ℕ} (a b : Fin N) (hab : a≠b) (g : Graph)
    (T : Finset Offer) (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N)
    (hg : ∀ e∈g,e.1<e.2) :
    bflRootedCopies (ladderAppend emptyLadder (some 0)) (by decide) N a b g =
      (allPairWedges T g (canonicalEdge a.val b.val)).card := by
  classical
  let f := bflBaseMap a b
  have hs : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  have hv : ∀ x ∈ (some 0 : Option ℕ),x<emptyLadder.last := by simp [emptyLadder]
  have hF : f∈ladderLiveRoster emptyLadder hs.1 N a b g := by
    rw [bflRole_empty_exact a b hab g]
    exact Finset.mem_singleton_self (show Fin (emptyLadder.last+1) → Fin N from f)
  have hCard := ladderAppend_roster_fiber_sum emptyLadder (some 0) hs hv N a b g
  rw [bflRole_empty_exact a b hab g] at hCard
  have hSum := Finset.sum_singleton
    (fun z : Fin (emptyLadder.last+1) → Fin N => (ladderAppendFiber emptyLadder (some 0) hs.1 N a b g z).card)
    (show Fin (emptyLadder.last+1) → Fin N from f)
  replace hCard := hCard.trans hSum
  change (ladderLiveRoster (ladderAppend emptyLadder (some 0)) (by decide) N a b g).card=_
  rw [hCard, ladderAppendFiber_card emptyLadder (some 0) hs hv N a b g f hF,
    ladderForwardCandidates_some emptyLadder g f 0 (by decide)]
  change (forwardCandidates f (bflHostNeighbors g b ∩ bflHostNeighbors g a)).card=_
  have hAvoid : Disjoint (bflHostNeighbors g b ∩ bflHostNeighbors g a) {a,b} := by
    apply Finset.disjoint_left.mpr
    intro v hv1 hv2
    have hvb := (Finset.mem_inter.mp hv1).1
    have hva := (Finset.mem_inter.mp hv1).2
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv2
    rcases hv2 with rfl|rfl
    · have K := hg _ ((Finset.mem_filter.mp hva).2)
      simp [canonicalEdge] at K
    · have K := hg _ ((Finset.mem_filter.mp hvb).2)
      simp [canonicalEdge] at K
  unfold forwardCandidates
  rw [bflBaseMap_images a b,Finset.sdiff_eq_self_iff_disjoint.mpr hAvoid,Finset.inter_comm]
  exact bflHostNeighbors_inter_card_wedges g a b hab T hT hg

end JSP960.RemovalTerminalLaw
