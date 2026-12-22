module

public import TrueFourCycleForwardSelectedCore
@[expose] public section

/-! Exact positive-extra forward base. Earlier paid faces contribute
their physical pivot and two born spokes when fresh; an older
nonbirth contributes only actual extra edges or marked ordinary
contacts. Thus every missing parent of the selected base is a repair
mark, even though the base itself need not be ancestrally closed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
noncomputable section

def forwardPositiveBase {m : ℕ} (L : BirthLog m) (S : Finset (Fin m)) : Finset Edge :=
  L.seed∪L.extra∪L.selectedBirthResources S

theorem forward_extra_no_resource_parent {m : ℕ} (L : BirthLog m)
    {e : Edge} (he : e∈L.extra) : L.resourceParent e=none := by
  classical
  unfold BirthLog.resourceParent
  apply dite_eq_right
  rintro ⟨⟨j,b⟩,h⟩
  change L.bornEdge j b=e at h
  exact Finset.disjoint_left.mp L.asEnrollment.disjoint (h ▸ L.bornEdge_ordinary j b) he

theorem forward_actual_positive_base_gap
    {m n : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (face : Fin n→Offer) (src : Fin n→Edge) (pos : Fin n→Option (Fin m))
    (hPast : ∀ i,src i∈L.seed ∨ ∃ j : Fin n,j < i ∧ src i∈faceEdges (face j))
    (hFresh : ∀ i j,pos i=some j → faceVerts (face i)=L.birthVertices j ∧ src i=L.pivot j)
    (hOld : ∀ i,pos i=none → face i∈offers ∧ L.asEnrollment.admitted (face i) ∧
      ¬L.asEnrollment.birthFace (face i)) :
    let S := (Finset.univ : Finset (Fin m)).filter fun j => ∃ i,pos i=some j
    let base := forwardPositiveBase L S
    base⊆L.asResourceForest.nodes ∧
    (∀ i,faceEdges (face i)⊆base∪L.repairMarks offers) ∧
    (∀ e∈base,∀ p,L.resourceParent e=some p → p∉base → p∈L.repairMarks offers) := by
  classical
  intro S base
  have hSeedSub : L.seed⊆base := fun _ he => Finset.mem_union_left _
    (Finset.mem_union_left _ he)
  have hExtraSub : L.extra⊆base := fun _ he => Finset.mem_union_left _
    (Finset.mem_union_right _ he)
  have hBorn (j : Fin m) (hj : j∈S) (b : Bool) : L.bornEdge j b∈base :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j,b),
      Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩,rfl⟩)
  have hNodes : base⊆L.asResourceForest.nodes := by
    intro e he
    change e∈within L.enrolled L.host
    rw [←L.enrolled_partition]
    rcases Finset.mem_union.mp he with h0|hB
    · rcases Finset.mem_union.mp h0 with hs|hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hs)
      · exact Finset.mem_union_right _ hx
    · exact Finset.mem_union_left _ (L.selectedBirthResources_ordinary S hB)
  have hAll (i : Fin n) : faceEdges (face i)⊆base∪L.repairMarks offers := by
    induction i using (measure (fun a : Fin n => a.val)).wf.induction with
    | h i ih =>
      cases hP : pos i with
      | none =>
        obtain ⟨hIn,hAd,hNo⟩ := hOld i hP
        intro e he
        rcases Finset.mem_union.mp (hAd.1 he) with ho|hx
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (exceptional_ordinary_contact_marked hIn hAd hNo he ho))
        · exact Finset.mem_union_left _ (hExtraSub hx)
      | some j =>
        obtain ⟨hF,hPivot⟩ := hFresh i j hP
        have hj : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hP⟩
        have hSrc : src i∈base∪L.repairMarks offers := by
          rcases hPast i with hs|⟨l,hl,he⟩
          · exact Finset.mem_union_left _ (hSeedSub hs)
          · exact ih l hl he
        intro e he
        rw [L.birthFace_edges j hF,←show src i=edge (L.parent j false) (L.parent j true) from hPivot] at he
        simp only [Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl|rfl
        · exact hSrc
        · exact Finset.mem_union_left _ (hBorn j hj false)
        · exact Finset.mem_union_left _ (hBorn j hj true)
  refine ⟨hNodes,hAll,?_⟩
  intro e he p hp ho
  rcases Finset.mem_union.mp he with h0|hB
  · rcases Finset.mem_union.mp h0 with hs|hx
    · exact (Option.some_ne_none p (hp.symm.trans (L.seed_is_root hs))).elim
    · exact (Option.some_ne_none p (hp.symm.trans (forward_extra_no_resource_parent L hx))).elim
  · obtain ⟨⟨j,b⟩,hj,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hj).1).2
    obtain ⟨hF,hPivot⟩ := hFresh i j hi
    have hPart : L.pivot j=p := Option.some.inj ((L.resourceParent_birth j b).symm.trans hp)
    have hpIn : p∈faceEdges (face i) := by
      rw [L.birthFace_edges j hF,←hPart]
      exact Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp (hAll i hpIn)).resolve_left ho

end
end JSP960.TrueFourCycle
