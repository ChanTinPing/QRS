module

public import TrueFourCycleNonincidentCrossEdge
public import TrueFourCycleNonincidentWordActualSupport
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Actual PhysicalInvocation
open JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C : Type*} {g : Graph} {os : List Offer}

def nonincidentVisitFaceSupport (seed : Finset Edge) (V : List PivotVisit) : Finset Edge :=
  seed ∪ (V.map PivotVisit.face).toFinset.biUnion faceEdges

theorem nonincident_cross_edge_adds_one_exact {m : ℕ} (L : BirthLog m)
    (i : Fin m) (y : ℕ) (hy : y∈L.initial)
    (hNoParent : ∀ b,L.parent i b≠y)
    (hCross : edge (L.label i) y ∈ L.host) :
    let F := insert (edge (L.label i) y) (L.seed ∪ birthResources L.label L.parent)
    L.seed⊆F ∧ F⊆L.host ∧ F.card=L.seed.card+2*m+1 := by
  classical
  intro F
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
  refine ⟨?_ ,?_,?_⟩
  · exact Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _)
  · intro z hz
    rcases Finset.mem_insert.mp hz with hz|hz
    · simpa [hz,cross,x] using hCross
    · rcases Finset.mem_union.mp hz with h|h
      · exact (Finset.mem_filter.mp (L.seedWithin h)).1
      · exact L.birthsInHost h
  · rw [show F.card=(L.seed∪paid).card+1 from
        Finset.card_insert_of_not_mem (fun h => (Finset.mem_union.mp h).elim hSeed hPaid),
      Finset.card_union_of_disjoint hDis]
    rw [show paid.card=2*m from birthResources_card L.label L.parent L.rank
      L.labelInj L.twoParents L.older]

theorem nonincident_literal_birth_face_support
    (P : Presentation O C g os)
    (hHost : ∀ T∈os, faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {pre post : List (Action C O)}
    (h : Chronology P seen (pre++post))
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (x y : ℕ) (hy : y∈seen) (hx : x∉seen)
    (hOld : x∈advance P seen pre)
    (hBefore : ∀ c o,Action.invoke c o∈pre → y∉faceVerts (P.kind o))
    (hXY : edge x y∈g.toFinset)
    (hCrossInWord : edge x y∈nonincidentVisitFaceSupport seed (timelineVisits P (pre++post))) :
    seed.card+2*(firstIntroductions seen (timelineVisits P (pre++post))).length+1≤
      (nonincidentVisitFaceSupport seed (timelineVisits P (pre++post))).card := by
  classical
  let B := h.birthLog P hHost hCanon hSeed
  have hxFull : x∈B.enrolled := by
    rw [show B.enrolled=advance P seen (pre++post) from h.birthLog_enrolled P hHost hCanon hSeed,
      advance_append]
    exact advance_extends P _ _ hOld
  change x∈seen∪Finset.univ.image B.label at hxFull
  have hxLabel : x∈Finset.univ.image B.label :=
    (Finset.mem_union.mp hxFull).resolve_left hx
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hxLabel
  have hXEarlier : B.label i∈advance P seen pre := hi.symm ▸ hOld
  obtain ⟨a,b,c,o,hxPre,_,hParent,_⟩ := full_birth_from_earlier_prefix P hHost h hCanon hSeed i hXEarlier
  have hMem : Action.invoke c o ∈ pre := by rw [hxPre]; simp
  have hChron : Chronology P seen (a++Action.invoke c o::b) := by
    rw [←hxPre]
    exact h.prefix P
  have hCat := (hChron.at_invoke P).1
  have hPar (j : Bool) : B.parent i j ≠ y := by
    intro hEq
    have hPivot := congrFun hParent j
    have hFace : (visit P c o).pivot j∈faceVerts (P.kind o) := by
      rw [←(visit_spec P hCat).1]
      cases j
      · exact (visit P c o).left_mem
      · exact (visit P c o).right_mem
    exact hBefore c o hMem (by simpa only [hPivot.trans hEq] using hFace)
  have hh := nonincident_cross_edge_adds_one_exact B i y hy hPar (by simpa only [hi] using hXY)
  have hPaid : birthResources B.label B.parent=
      listedBirthEdges (firstIntroductions seen (timelineVisits P (pre++post))) := by
    ext e
    rw [mem_listedBirthEdges]
    exact IntroductionTrace.mem_birthResources_iff (h.invoked_legal P hHost).first_legal hCanon hSeed e
  have hSub : insert (edge (B.label i) y) (B.seed∪birthResources B.label B.parent) ⊆
      nonincidentVisitFaceSupport seed (timelineVisits P (pre++post)) := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · simpa only [hi] using hCrossInWord
    · rcases Finset.mem_union.mp he with hS|hR
      · exact Finset.mem_union_left _ hS
      · rw [hPaid,mem_listedBirthEdges] at hR
        obtain ⟨v,hV,j,rfl⟩ := hR
        have hv := (firstIntroductions_sublist seen (timelineVisits P (pre++post))).subset hV
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨v.face,List.mem_toFinset.mpr (List.mem_map_of_mem hv),v.spoke_in_face j⟩)
  exact hh.2.2.symm.le.trans (Finset.card_le_card hSub)

end
end JSP960.TrueFourCycle
