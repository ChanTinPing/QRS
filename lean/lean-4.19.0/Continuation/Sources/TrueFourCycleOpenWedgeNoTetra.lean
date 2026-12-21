module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleNativeActualTetraReplay
public import BookJointSurvivalZeroExtra

public import BookSingleSurvivalAllPairPool
@[expose] public section

/-! A two-face geometric K4 is not an actual tetra frame.  The
ordinary-born vertex in a true tetra frame supplies the third real
face, which completes coverage of all three synthetic seed edges. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.AllPairPool
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 12000000 in
theorem no_actual_tetra_frame_if_seed_edge_has_no_real_face
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {T : Offer} {full : List (Action C O)}
    (h : Chronology P (faceVerts T) full) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (fake : Edge) (hf : fake∈faceEdges T) (hNo : ∀ U∈os,fake∉faceEdges U)
    {x y : ℕ} (hxy : x≠y) (hOne : (h.birthLog P hHost hCanon hSeed).extra={edge x y}) :
    ¬NativeActualTetraFrame (h.birthLog P hHost hCanon hSeed).asEnrollment T os.toFinset x y := by
  classical
  intro hF
  let L := h.birthLog P hHost hCanon hSeed
  obtain ⟨U,V,_,hUV,z,w,hzw,hzx,hzy,hwx,hwy,hU,hV,hT,hxz,hxw,_,_,hzw'⟩ := hF
  have hUo : U∈os := List.mem_toFinset.mp
    ((Finset.mem_filter.mp (show U∈oneExtraFaces L.asEnrollment os.toFinset (edge x y) by rw [hUV]; simp)).1)
  have hVo : V∈os := List.mem_toFinset.mp
    ((Finset.mem_filter.mp (show V∈oneExtraFaces L.asEnrollment os.toFinset (edge x y) by rw [hUV]; simp)).1)
  have hXI : x∉L.initial := by
    intro hM
    have hXS : edge x y∈L.seed := by
      apply edge_mem_faceEdges_iff.mpr
      exact ⟨hM,by rw [hT]; simp,hxy⟩
    have hX : edge x y∈L.extra := hOne.symm ▸ Finset.mem_singleton_self _
    exact (Finset.mem_sdiff.mp hX).2 (Finset.mem_union_left _ hXS)
  have hXE : x∈L.enrolled := endpoint_enrolled_of_ordinary L hxz (by simp)
  obtain ⟨i,hi⟩ := enrolled_nonseed_born L hXE hXI
  have hxR : 0<L.rank x := hi ▸ L.freshRank i
  have hzR : L.rank z=0 := L.initRank z (by change z∈faceVerts T; rw [hT]; simp)
  have hwR : L.rank w=0 := L.initRank w (by change w∈faceVerts T; rw [hT]; simp)
  have hXW : edge w x∈L.ordinary := (edge_comm x w) ▸ hxw
  have hXZ : edge z x∈L.ordinary := (edge_comm x z) ▸ hxz
  have hNot' : edge w x∉L.seed := by
    intro hh
    exact hXI (edge_mem_faceEdges_iff.mp (show edge w x∈faceEdges T from hh)).2.1
  have hLink : ascendingAnchorLink L.asEnrollment z w x :=
    ⟨⟨hzw.symm,hzx.symm,hwx,hzw',hXZ,hXW,hNot'⟩,by
      change L.rank w<L.rank x
      omega⟩
  have hP : L.backSlots x={z,w} := ordinary_anchor_link_is_two_actual_backslots hzR hLink
  obtain ⟨W,hW⟩ := offer_exists_on_three x z w hzx.symm hwx hzw.symm
  have hB : L.asEnrollment.birthFace W := by
    refine ⟨x,by rw [hW]; simp,hxR,?_⟩
    change faceVerts W=insert x (L.backSlots x)
    rw [hW,hP]
  obtain ⟨c,o,ho,he⟩ := h.birthFace_was_invoked P hHost hCanon hSeed hB
  obtain ⟨pre,suf,hFull⟩ := List.append_of_mem ho
  have hAt := (hFull ▸ h : Chronology P (faceVerts T) (pre++Action.invoke c o::suf)).at_invoke P
  have hWo : W∈os := he ▸ (P.sound c o hAt.1).1
  have hE₁ : edge y z∈faceEdges U :=
    edge_mem_faceEdges_iff.mpr ⟨by rw [hU]; simp,by rw [hU]; simp,hzy.symm⟩
  have hE₂ : edge y w∈faceEdges V :=
    edge_mem_faceEdges_iff.mpr ⟨by rw [hV]; simp,by rw [hV]; simp,hwy.symm⟩
  have hE₃ : edge z w∈faceEdges W :=
    edge_mem_faceEdges_iff.mpr ⟨by rw [hW]; simp,by rw [hW]; simp,hzw⟩
  rw [faceEdges_eq_of_three (show y∈faceVerts T by rw [hT]; simp)
    (show z∈faceVerts T by rw [hT]; simp) (show w∈faceVerts T by rw [hT]; simp)
    hzy.symm hwy.symm hzw] at hf
  simp only [Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with he|he|he
  · exact hNo U hUo (he.symm ▸ hE₁)
  · exact hNo V hVo (he.symm ▸ hE₂)
  · exact hNo W hWo (he.symm ▸ hE₃)

end
end JSP960.TrueFourCycle
