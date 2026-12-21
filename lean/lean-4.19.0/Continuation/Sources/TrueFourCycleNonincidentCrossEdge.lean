module

public import BookJointSurvivalBirthLog
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

/-- In the word-only birth log with the fourth rim vertex pre-seen,
the first genuine cross-edge (xy) cannot pay for either endpoint's birth.
The fourth root is not born, and the outside endpoint was born before
the first use of that root (so it was not one of the two parents).
The lemma charges the cross-edge once and uses no probabilistic input. -/
theorem nonincident_cross_edge_adds_one {m : ℕ} (L : BirthLog m)
    (i : Fin m) (y : ℕ) (hy : y∈L.initial)
    (hNoParent : ∀ b,L.parent i b≠y)
    (hCross : edge (L.label i) y ∈ L.host) :
    ∃ F : Finset Edge, L.seed⊆F ∧ F⊆L.host ∧ F.card=L.seed.card+2*m+1 := by
  classical
  let x := L.label i
  let cross := edge x y
  let paid := birthResources L.label L.parent
  have hx : x∉L.initial := fun h=>(L.freshRank i).ne' (L.initRank x h)
  have hSeed : cross∉L.seed := by
    intro h
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp (L.seedWithin h)
    rcases le_total x y with hxy|hyx
    · have hxx : x∈L.initial := by simpa [cross,edge_of_le hxy] using ha
      exact hx hxx
    · have hxx : x∈L.initial := by simpa [cross,edge_comm x y,edge_of_le hyx] using hb
      exact hx hxx
  have hPaid : cross∉paid := by
    intro h
    obtain ⟨⟨j,b⟩,_,he⟩ := Finset.mem_image.mp h
    change edge (L.label j) (L.parent j b)=edge (L.label i) y at he
    rcases edge_eq_iff.mp he with ⟨hj,hb⟩|⟨hj,_⟩
    · have hi := L.labelInj hj
      subst j
      exact hNoParent b hb
    · apply (L.freshRank j).ne'
      rw [hj]
      exact L.initRank y hy
  have hDis : Disjoint L.seed paid := by
    apply birthResources_disjoint_seed _ _ _ L.rank
    · intro z hz
      obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp (L.seedWithin hz)
      exact ⟨L.initRank _ ha,L.initRank _ hb⟩
    · exact L.freshRank
  let F := insert cross (L.seed∪paid)
  refine ⟨F,?_ ,?_,?_⟩
  · exact Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _)
  · intro z hz
    rcases Finset.mem_insert.mp hz with hz|hz
    · simpa [hz,cross,x] using hCross
    · rcases Finset.mem_union.mp hz with h|h
      · exact (Finset.mem_filter.mp (L.seedWithin h)).1
      · exact L.birthsInHost h
  · rw [show F.card=(L.seed∪paid).card+1 from
        Finset.card_insert_of_not_mem (by simp [hSeed,hPaid]),
      Finset.card_union_of_disjoint hDis]
    rw [show paid.card=2*m from birthResources_card L.label L.parent L.rank
      L.labelInj L.twoParents L.older]

end
end JSP960.TrueFourCycle
