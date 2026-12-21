module

public import TrueFourCycleActualBraceNoConflict
public import TrueFourCycleTwoBornColours
@[expose] public section

/-! Identify the exact genuine shared-type cover of a repaired
retained scaffold. A type incident to two retained resources is
either a named retained birth or an exceptional (non-birth) face
on the already registered support. Merely eager reads need not
invoke that type; the two focus edges already witness all of its
endpoints. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem face_vertices_subset_two_edge_ends {T : Offer} {a b : Edge}
    (ha : a ∈ faceEdges T) (hb : b ∈ faceEdges T) (hab : a ≠ b) :
    faceVerts T ⊆ edgeEnds a ∪ edgeEnds b := by
  have ha' := mem_faceEdges.mp ha
  have hb' := mem_faceEdges.mp hb
  simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at ha' hb'
  rcases ha' with rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl <;>
    simp_all [edgeEnds,faceVerts,Finset.insert_subset_iff]

def admittedExceptionalTypes {m : ℕ} (L : BirthLog m) (offers : Finset Offer) : Finset Offer := by
  classical
  exact offers.filter (fun T => decide (L.asEnrollment.admitted T ∧ ¬ L.asEnrollment.birthFace T))

def sharedScaffoldEdges {m : ℕ} (L : BirthLog m) (M : Finset Edge) : Finset Edge :=
  (L.asResourceForest.retain M ∪ L.seed) ∪ L.extra

theorem sharedScaffoldEdges_enrolled {m : ℕ} (L : BirthLog m) (M : Finset Edge) :
    sharedScaffoldEdges L M ⊆ within L.enrolled L.host := by
  classical
  intro e he
  rcases Finset.mem_union.mp he with he|he
  · rcases Finset.mem_union.mp he with he|he
    · exact (Finset.mem_filter.mp he).1
    · exact L.ordinaryWithin (Finset.mem_union_left _ he)
  · exact (Finset.mem_sdiff.mp he).1

theorem genuine_shared_type_is_retained_birth_or_exceptional {m : ℕ}
    (L : BirthLog m) (M : Finset Edge) (offers : Finset Offer)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {T : Offer} (hT : T ∈ offers) (hTHost : faceEdges T ⊆ L.host) (hEnabled : enabled L.seed T = true)
    {e f : Edge} (he : e ∈ faceEdges T) (hf : f ∈ faceEdges T) (hNe : e ≠ f)
    (heK : e ∈ sharedScaffoldEdges L M) (hfK : f ∈ sharedScaffoldEdges L M) :
    T ∈ L.retainedBirthTypes M ty ∪ admittedExceptionalTypes L offers := by
  classical
  by_cases hB : L.asEnrollment.birthFace T
  · obtain ⟨i,hi⟩ := L.birthFace_index hB
    have hEq : T = ty i := offer_eq_of_verts_eq (hi.trans (hTy i).symm)
    have hFaces := L.birthFace_edges i hi
    let p := edge (L.parent i false) (L.parent i true)
    have hChild (a : Edge) (ha : a ∈ faceEdges T) (h : a ≠ p) :
        a = L.bornEdge i false ∨ a = L.bornEdge i true := by
      rw [hFaces] at ha
      rcases Finset.mem_insert.mp ha with ha|ha
      · exact False.elim (h ha)
      · exact Finset.mem_insert.mp ha |>.imp id (fun h => Finset.mem_singleton.mp h)
    obtain ⟨u,huK,⟨v,hv⟩⟩ : ∃ u, u ∈ sharedScaffoldEdges L M ∧ ∃ v, u = L.bornEdge i v := by
      by_cases heP : e = p
      · obtain h|h := hChild f hf (fun h => hNe (heP.trans h.symm))
        · exact ⟨f,hfK,false,h⟩
        · exact ⟨f,hfK,true,h⟩
      · obtain h|h := hChild e he heP
        · exact ⟨e,heK,false,h⟩
        · exact ⟨e,heK,true,h⟩
    subst u
    have hSd : Disjoint L.seed (birthResources L.label L.parent) :=
      birthResources_disjoint_seed L.seed L.label L.parent L.rank
        (fun f hf => by
          obtain ⟨hx,hy⟩ := (Finset.mem_filter.mp (L.seedWithin hf)).2
          exact ⟨L.initRank _ hx,L.initRank _ hy⟩) L.freshRank
    have hBorn : L.bornEdge i v ∈ birthResources L.label L.parent :=
      Finset.mem_image.mpr ⟨(i,v),Finset.mem_univ _,rfl⟩
    have hRet : L.bornEdge i v ∈ L.asResourceForest.retain M := by
      rcases Finset.mem_union.mp huK with hu|hu
      · exact (Finset.mem_union.mp hu).resolve_right
          (fun h => Finset.disjoint_left.mp hSd h hBorn)
      · exact False.elim ((Finset.mem_sdiff.mp hu).2 (L.bornEdge_ordinary i v))
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hRet⟩,hEq.symm⟩
  · apply Finset.mem_union_right
    have hs (u : Edge) (hu : u ∈ sharedScaffoldEdges L M) : edgeEnds u ⊆ L.enrolled := by
      have hh := (Finset.mem_filter.mp (sharedScaffoldEdges_enrolled L M hu)).2
      simpa only [edgeEnds,Finset.insert_subset_iff,Finset.singleton_subset_iff] using hh
    have hAd : L.asEnrollment.admitted T :=
      ⟨L.known_face_registered T hTHost ((face_vertices_subset_two_edge_ends he hf hNe).trans
        (Finset.union_subset (hs e heK) (hs f hfK))),hEnabled⟩
    unfold admittedExceptionalTypes
    exact Finset.mem_filter.mpr ⟨hT,decide_eq_true ⟨hAd,hB⟩⟩

end
end JSP960.TrueFourCycle
