module

public import BookPrivateCavityWalkExposure
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open scoped BigOperators

noncomputable local instance : DecidableEq Offer := Classical.decEq _

def offEndpoint (u : ℕ) (e : Edge) : ℕ := if e.1=u then e.2 else e.1

theorem star_edge_offEndpoint (u : ℕ) (e : Edge) (hs : e.1 < e.2) (he : endpointOf e u) :
    edge u (offEndpoint u e) = e ∧ offEndpoint u e ≠ u := by
  rcases e with ⟨i,j⟩
  have hi : i < j := hs
  rcases he with h | h
  · change i = u at h
    subst u
    simp [offEndpoint,edge_of_le hi.le,ne_of_gt hi]
  · change j = u at h
    subst u
    simp [offEndpoint,edge_comm j i,edge_of_le hi.le,ne_of_lt hi]

theorem offEndpoint_mem_face (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (a : CutFace os) (u : ℕ) (e : CutEdge g)
    (he : e ∈ physicalFace g os hw a) : offEndpoint u e.1 ∈ faceVerts a.1 := by
  have hh := face_edge_endpoints ((mem_physicalFace g os hw a e).mp he)
  unfold offEndpoint
  split
  · exact hh.2
  · exact hh.1

theorem actual_link_spokes
    (g : Graph) (os : Finset Offer) (hw : ∀ a ∈ os, Eligible g a)
    (hpool : ∀ a, Eligible g a → a ∈ os) (hSorted : ∀ e ∈ g.toFinset, e.1 < e.2)
    (u : GraphVertex g) (e f : CutEdge g) :
    linkRelation g os hw u e f ↔ endpointOf e.1 u.1 ∧ endpointOf f.1 u.1 ∧
      offEndpoint u.1 e.1 ≠ offEndpoint u.1 f.1 ∧
      edge (offEndpoint u.1 e.1) (offEndpoint u.1 f.1) ∈ g.toFinset := by
  classical
  constructor
  · rintro ⟨he,hf,hne,a,ha,hb⟩
    have hE := star_edge_offEndpoint u.1 e.1 (hSorted e.1 e.2) he
    have hF := star_edge_offEndpoint u.1 f.1 (hSorted f.1 f.2) hf
    have hN : offEndpoint u.1 e.1 ≠ offEndpoint u.1 f.1 := by
      intro h
      apply hne
      apply Subtype.ext
      rw [← hE.1, ← hF.1, h]
    refine ⟨he,hf,hN,List.mem_toFinset.mpr ?_⟩
    exact eligible_iff_edges.mp (hw a.1 a.2) _ (mem_faceEdges.mp
      (edge_mem_faceEdges_iff.mpr ⟨offEndpoint_mem_face g os hw a u.1 e ha,
        offEndpoint_mem_face g os hw a u.1 f hb,hN⟩))
  · rintro ⟨he,hf,hN,hg⟩
    have hE := star_edge_offEndpoint u.1 e.1 (hSorted e.1 e.2) he
    have hF := star_edge_offEndpoint u.1 f.1 (hSorted f.1 f.2) hf
    obtain ⟨a,_,ha⟩ := physical_offer_on_three u.1 (offEndpoint u.1 e.1) (offEndpoint u.1 f.1)
      (Ne.symm hE.2) (Ne.symm hF.2) hN
    rw [hE.1,hF.1] at ha
    have hA : Eligible g a := eligible_iff_edges.mpr (by
      intro x hx
      have hx' := mem_faceEdges.mpr hx
      rw [ha] at hx'
      rcases Finset.mem_insert.mp hx' with h | h
      · exact List.mem_toFinset.mp (h.symm ▸ e.2)
      rcases Finset.mem_insert.mp h with h | h
      · exact List.mem_toFinset.mp (h.symm ▸ f.2)
      · exact List.mem_toFinset.mp ((Finset.mem_singleton.mp h).symm ▸ hg))
    let t : CutFace os := ⟨a,hpool a hA⟩
    refine ⟨he,hf,(fun h => hN (by rw [h])),t,?_⟩
    constructor
    · apply (mem_physicalFace g os hw t e).mpr
      rw [show t.1 = a from rfl,ha]
      simp
    · apply (mem_physicalFace g os hw t f).mpr
      rw [show t.1 = a from rfl,ha]
      simp


theorem offEndpoint_of_spoke (u v : ℕ) (h : u ≠ v) :
    offEndpoint u (edge u v) = v := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [offEndpoint,edge_of_le h.le]
  · rw [edge_comm u v]
    simp [offEndpoint,edge_of_le h.le,ne_of_lt h]

theorem spoke_endpoint (u v : ℕ) : endpointOf (edge u v) u := by
  unfold endpointOf
  rcases le_total u v with h | h
  · rw [edge_of_le h]
    exact Or.inl rfl
  · rw [edge_comm u v,edge_of_le h]
    exact Or.inr rfl

noncomputable local instance (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (x : GraphVertex g) :
    DecidableRel (linkRelation g os hw x) := fun _ _ => Classical.propDecidable _

noncomputable def simpleLinkWheelEquiv
    (N r : ℕ) (g : Graph) (os : Finset Offer) (hw : ∀ a ∈ os, Eligible g a)
    (hpool : ∀ a, Eligible g a → a ∈ os) (hSorted : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hBounds : ∀ e ∈ g.toFinset, e.2 < N) (u : GraphVertex g) :
    {f : CycleTuple (linkRelation g os hw u) r // Function.Injective f.1} ≃
    ↥(motifLive (Finset.univ : Finset (WheelEmbedding N r u.1)) wheelRequired g) := by
  classical
  let adj := linkRelation g os hw u
  let L := {f : CycleTuple adj r // Function.Injective f.1}
  let W := ↥(motifLive (Finset.univ : Finset (WheelEmbedding N r u.1)) wheelRequired g)
  let fwd (p : L) : W := by
    have hE (i : Fin (r+3)) := (actual_link_spokes g os hw hpool hSorted u _ _).mp (p.1.2 i)
    have hs (i : Fin (r+3)) :=
      star_edge_offEndpoint u.1 (p.1.1 i).1 (hSorted _ (p.1.1 i).2) (hE i).1
    let w (i : Fin (r+3)) : Fin N := ⟨offEndpoint u.1 (p.1.1 i).1, by
      have h := hBounds _ (p.1.1 i).2
      have hh := hSorted _ (p.1.1 i).2
      unfold offEndpoint; split <;> omega⟩
    let q : WheelEmbedding N r u.1 := ⟨⟨w,fun i j h => by
      apply p.2
      apply Subtype.ext
      have hh := congrArg Fin.val h
      change offEndpoint u.1 (p.1.1 i).1 = offEndpoint u.1 (p.1.1 j).1 at hh
      rw [← (hs i).1,← (hs j).1,hh]⟩,fun i => (hs i).2⟩
    refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp h
      change edge u.1 (offEndpoint u.1 (p.1.1 k).1) ∈ g.toFinset
      rw [(hs k).1]
      exact (p.1.1 k).2
    · obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp h
      exact (hE k).2.2.2
  let back (p : W) : L := by
    let f (i : Fin (r+3)) : CutEdge g := ⟨spokeOf p.1 i,
      (wheel_rim_valid g p.1 (Finset.mem_filter.mp p.2).2 i).1⟩
    refine ⟨⟨f,?_⟩,?_⟩
    · intro i
      apply (actual_link_spokes g os hw hpool hSorted u _ _).mpr
      refine ⟨spoke_endpoint _ _,spoke_endpoint _ _,?_⟩
      change offEndpoint u.1 (edge u.1 (p.1.rim i).1) ≠
        offEndpoint u.1 (edge u.1 (p.1.rim (rimNext i)).1) ∧
        edge (offEndpoint u.1 (edge u.1 (p.1.rim i).1))
          (offEndpoint u.1 (edge u.1 (p.1.rim (rimNext i)).1)) ∈ g.toFinset
      rw [offEndpoint_of_spoke _ _ (Ne.symm (p.1.noHub i)),
        offEndpoint_of_spoke _ _ (Ne.symm (p.1.noHub (rimNext i)))]
      exact ⟨fun h => rimNext_ne i ((p.1.rim.injective (Fin.ext h)).symm),
        (wheel_rim_valid g p.1 (Finset.mem_filter.mp p.2).2 i).2.2⟩
    · intro i j hij
      exact spokeOf_injective p.1 (congrArg Subtype.val hij)
  refine ⟨fwd,back,?_,?_⟩
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change edge u.1 (offEndpoint u.1 (p.1.1 i).1) = (p.1.1 i).1
    exact (star_edge_offEndpoint u.1 _ (hSorted _ (p.1.1 i).2) (p.1.2 i).1).1
  · intro p
    apply Subtype.ext
    have hr : (fwd (back p)).1.rim = p.1.rim := by
      apply DFunLike.ext
      intro i
      apply Fin.ext
      exact offEndpoint_of_spoke u.1 (p.1.rim i).1 (Ne.symm (p.1.noHub i))
    cases hq : (fwd (back p)).1
    cases hp : p.1
    rw [hq,hp] at hr
    cases hr
    rfl

theorem simple_link_cycle_count
    (N r : ℕ) (g : Graph) (os : Finset Offer) (hw : ∀ a ∈ os, Eligible g a)
    (hpool : ∀ a, Eligible g a → a ∈ os) (hSorted : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hBounds : ∀ e ∈ g.toFinset, e.2 < N) (u : GraphVertex g) :
    Fintype.card {f : CycleTuple (linkRelation g os hw u) r // Function.Injective f.1} =
      (motifLive (Finset.univ : Finset (WheelEmbedding N r u.1)) wheelRequired g).card := by
  classical
  exact (Fintype.card_congr (simpleLinkWheelEquiv N r g os hw hpool hSorted hBounds u)).trans
    (Fintype.card_coe _)


theorem physical_walk_simple_degenerate_split
    (N r : ℕ) (g : Graph) (os : Finset Offer) (hw : ∀ a ∈ os, Eligible g a)
    (hpool : ∀ a, Eligible g a → a ∈ os) (hSorted : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hBounds : ∀ e ∈ g.toFinset, e.2 < N) (u : GraphVertex g) :
    closedWalkCount (linkRelation g os hw u) (r+3) =
      (motifLive (Finset.univ : Finset (WheelEmbedding N r u.1)) wheelRequired g).card +
      Fintype.card {f : CycleTuple (linkRelation g os hw u) r // ¬Function.Injective f.1} := by
  classical
  rw [← cycleTuple_card]
  rw [← simple_link_cycle_count N r g os hw hpool hSorted hBounds u]
  rw [Fintype.card_subtype_compl]
  have hsub := Fintype.card_le_of_injective
    (Subtype.val : {f : CycleTuple (linkRelation g os hw u) r // Function.Injective f.1} →
      CycleTuple (linkRelation g os hw u) r) Subtype.val_injective
  omega

end JSP960.BookPrivateCavity

