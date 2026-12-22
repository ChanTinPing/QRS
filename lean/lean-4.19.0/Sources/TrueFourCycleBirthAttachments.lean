module

public import TrueFourCycleAttachmentForest
public import TrueFourCycleCanonicalSharedCore
@[expose] public section

/-! Expose both resources of every retained ordinary birth, plus all
seed/exceptional resources. This converts the actual repaired physical
resource forest to the attachment partition used by core compilation. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def siblingResources {m : ℕ} (L : BirthLog m) (M : Finset Edge) : Finset Edge :=
  (L.retainedBirths M).biUnion (fun i => {L.bornEdge i false,L.bornEdge i true})

def siblingClosedCore {m : ℕ} (L : BirthLog m) (M : Finset Edge) : Finset Edge :=
  sharedScaffoldEdges L M ∪ siblingResources L M

theorem retainedBirth_of_born_mem_scaffold {m : ℕ} (L : BirthLog m)
    (M : Finset Edge) (i : Fin m) (b : Bool)
    (h : L.bornEdge i b ∈ sharedScaffoldEdges L M) : i ∈ L.retainedBirths M := by
  have hb := L.bornEdge_ordinary i b
  have hSd : Disjoint L.seed (birthResources L.label L.parent) :=
    birthResources_disjoint_seed L.seed L.label L.parent L.rank
      (fun f hf => by
        obtain ⟨hx,hy⟩ := (Finset.mem_filter.mp (L.seedWithin hf)).2
        exact ⟨L.initRank _ hx,L.initRank _ hy⟩) L.freshRank
  have hBorn : L.bornEdge i b ∈ birthResources L.label L.parent :=
    Finset.mem_image.mpr ⟨(i,b),Finset.mem_univ _,rfl⟩
  have hRet : L.bornEdge i b ∈ L.asResourceForest.retain M := by
    rcases Finset.mem_union.mp h with ho|he
    · exact (Finset.mem_union.mp ho).resolve_right
        (fun hs => Finset.disjoint_left.mp hSd hs hBorn)
    · exact False.elim ((Finset.mem_sdiff.mp he).2 hb)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hRet⟩

theorem mem_siblingClosedCore_birth_iff {m : ℕ} (L : BirthLog m)
    (M : Finset Edge) (i : Fin m) (b : Bool) :
    L.bornEdge i b ∈ siblingClosedCore L M ↔ i ∈ L.retainedBirths M := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · exact retainedBirth_of_born_mem_scaffold L M i b h
    · obtain ⟨j,hj,hs⟩ := Finset.mem_biUnion.mp h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with hf|ht
      · have hi : (i,b) = (j,false) := L.birth_code_injective hf
        have he : i = j := congrArg Prod.fst hi
        subst i
        exact hj
      · have hi : (i,b) = (j,true) := L.birth_code_injective ht
        have he : i = j := congrArg Prod.fst hi
        subst i
        exact hj
  · intro hi
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨i,hi,?_⟩
    cases b <;> simp

theorem siblingClosedCore_enrolled {m : ℕ} (L : BirthLog m) (M : Finset Edge) :
    siblingClosedCore L M ⊆ within L.enrolled L.host := by
  intro e he
  rcases Finset.mem_union.mp he with h|h
  · exact sharedScaffoldEdges_enrolled L M h
  · obtain ⟨i,_,hs⟩ := Finset.mem_biUnion.mp h
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact L.ordinaryWithin (L.bornEdge_ordinary i false)
    · exact L.ordinaryWithin (L.bornEdge_ordinary i true)

theorem siblingClosedCore_parent {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    {e p : Edge} (he : e ∈ siblingClosedCore L M) (hp : L.resourceParent e = some p) :
    p ∈ siblingClosedCore L M := by
  classical
  by_cases hBorn : ∃ w : Fin m × Bool, L.bornEdge w.1 w.2 = e
  · obtain ⟨⟨i,b⟩,rfl⟩ := hBorn
    have hi := (mem_siblingClosedCore_birth_iff L M i b).mp he
    obtain ⟨_,c,hc⟩ := Finset.mem_filter.mp hi
    have hSame : L.resourceParent (L.bornEdge i c) = some p :=
      (L.resourceParent_birth i c).trans ((L.resourceParent_birth i b).symm.trans hp)
    have hParent := L.asResourceForest.retain_closed M _ hc p hSame
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hParent))
  · have hn : L.resourceParent e = none := dite_eq_right hBorn
    rw [hn] at hp
    contradiction

def birthLogBoundaryForest {m : ℕ} (L : BirthLog m) (M : Finset Edge) :
    RootedBoundaryForest Edge where
  nodes := within L.enrolled L.host
  core := siblingClosedCore L M
  coreIn := siblingClosedCore_enrolled L M
  rank := L.resourceRank
  parent := L.resourceParent
  rooted := by
    intro e hNode hParent
    have he : e ∈ L.ordinary ∪ L.extra := L.enrolled_partition.symm ▸ hNode
    rcases Finset.mem_union.mp he with ho|hx
    · rcases Finset.mem_union.mp ho with hs|hb
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hs))
      · obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp hb
        have hn := L.resourceParent_birth i b
        rw [hn] at hParent
        contradiction
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  older := fun e he p hp => ⟨L.asResourceForest.closed e he p hp,L.asResourceForest.depth_strict e he p hp⟩
  upCore := fun _ he _ hp => siblingClosedCore_parent L M he hp

theorem exceptional_face_inside_sibling_core {m : ℕ} (L : BirthLog m)
    (offers : Finset Offer) {T : Offer} (hEx : T ∈ admittedExceptionalTypes L offers) :
    faceEdges T ⊆ (birthLogBoundaryForest L (L.repairMarks offers)).core := by
  classical
  simp only [admittedExceptionalTypes,Finset.mem_filter,decide_eq_true_eq] at hEx
  obtain ⟨ht,hAd,hNo⟩ := hEx
  intro e he
  rcases Finset.mem_union.mp (hAd.1 he) with hO|hE
  · have hMark := exceptional_ordinary_contact_marked ht hAd hNo he hO
    have hNode : e ∈ L.asResourceForest.nodes := L.ordinaryWithin hO
    have hR : e ∈ L.asResourceForest.retain (L.repairMarks offers) :=
      Finset.mem_filter.mpr ⟨hNode,e,Finset.mem_union_left _ hMark,Relation.ReflTransGen.refl⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hR))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hE)

theorem admitted_face_core_or_single_lane {m : ℕ} (L : BirthLog m)
    (offers : Finset Offer) {T : Offer} (hT : T ∈ offers) (hAd : L.asEnrollment.admitted T) :
    let F := birthLogBoundaryForest L (L.repairMarks offers)
    faceEdges T ⊆ F.core ∨
      ∃ i ∈ F.core, ∀ e ∈ faceEdges T, F.nearestCore e = i := by
  classical
  intro F
  by_cases hBirth : L.asEnrollment.birthFace T
  · obtain ⟨j,hj⟩ := L.birthFace_index hBirth
    let p := edge (L.parent j false) (L.parent j true)
    have hTF : faceEdges T = {p,L.bornEdge j false,L.bornEdge j true} := L.birthFace_edges j hj
    rw [hTF]
    have h₀ : L.bornEdge j false ∈ F.nodes := L.ordinaryWithin (L.bornEdge_ordinary j false)
    have h₁ : L.bornEdge j true ∈ F.nodes := L.ordinaryWithin (L.bornEdge_ordinary j true)
    have hp₀ : F.parent (L.bornEdge j false) = some p := L.resourceParent_birth j false
    have hp₁ : F.parent (L.bornEdge j true) = some p := L.resourceParent_birth j true
    have hTwin : L.bornEdge j false ∈ F.core ↔ L.bornEdge j true ∈ F.core :=
      (mem_siblingClosedCore_birth_iff L _ j false).trans (mem_siblingClosedCore_birth_iff L _ j true).symm
    rcases F.sibling_face_clean p _ _ h₀ h₁ hp₀ hp₁ hTwin with h|h
    · exact Or.inl h
    · exact Or.inr ⟨F.nearestCore p,F.nearestCore_mem p (F.older _ h₀ p hp₀).1,h⟩
  · exact Or.inl (exceptional_face_inside_sibling_core L offers
      (Finset.mem_filter.mpr ⟨hT,decide_eq_true ⟨hAd,hBirth⟩⟩))

end
end JSP960.TrueFourCycle
