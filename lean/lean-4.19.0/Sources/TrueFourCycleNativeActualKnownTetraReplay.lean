module

public import TrueFourCycleNativeActualOpenInducedList
public import TrueFourCycleNativeTetraNamedSeed
@[expose] public section

/-! Absorbing a genuine tetrahedral frame adds exactly the one
outside vertex, whose two ordinary parent slots are forced.
The four-point preplant is the full physical K4. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 16000000 in
theorem literal_tetra_frame_preplants_known_clean_same_actions
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {T : Offer} {full : List (Action C O)}
    (h : Chronology P (faceVerts T) full) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    {x y : ℕ} (hxy : x≠y)
    (hOne : (h.birthLog P hHost hCanon hSeed).extra={edge x y})
    (hF : NativeActualTetraFrame (h.birthLog P hHost hCanon hSeed).asEnrollment T os.toFinset x y) :
    let S := insert x (faceVerts T)
    let core := tetraNamedSeed S
    S.card=4 ∧ within S g.toFinset=core ∧ faceEdges T⊆core ∧
    S⊆advance P (faceVerts T) full ∧ Chronology P S full ∧ extraSnapshot P core S full=∅ := by
  classical
  intro S core
  let L := h.birthLog P hHost hCanon hSeed
  obtain ⟨U,V,_,_,z,w,hzw,hzx,hzy,hwx,hwy,_,_,hT,hxz,hxw,hyz,hyw,hzw'⟩ := hF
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
    intro hf
    exact hXI (edge_mem_faceEdges_iff.mp (show edge w x∈faceEdges T from hf)).2.1
  have hLink : ascendingAnchorLink L.asEnrollment z w x :=
    ⟨⟨hzw.symm,hzx.symm,hwx,hzw',hXZ,hXW,hNot'⟩,by
      change L.rank w<L.rank x
      omega⟩
  have hP : L.backSlots x={z,w} := ordinary_anchor_link_is_two_actual_backslots hzR hLink
  have host (f : Edge) (hf : f∈L.ordinary) : f∈g.toFinset := (Finset.mem_filter.mp (L.ordinaryWithin hf)).1
  have hxyH : edge x y∈g.toFinset := by
    have he : edge x y∈L.extra := hOne.symm ▸ Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
  have hAll : core⊆g.toFinset := by
    intro e he
    obtain ⟨h₁,h₂,hlt⟩ := mem_tetraNamedSeed.mp he
    have hs₁ : e.1=x∨e.1=y∨e.1=z∨e.1=w := by
      change e.1∈insert x (faceVerts T) at h₁
      rwa [hT,Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at h₁
    have hs₂ : e.2=x∨e.2=y∨e.2=z∨e.2=w := by
      change e.2∈insert x (faceVerts T) at h₂
      rwa [hT,Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at h₂
    have hSort : edge e.1 e.2=e := edge_of_le hlt.le
    rw [←hSort]
    rcases hs₁ with h₁|h₁|h₁|h₁ <;> rcases hs₂ with h₂|h₂|h₂|h₂ <;>
      rw [h₁,h₂] at hlt ⊢
    all_goals first | omega | exact hxyH | exact host _ hxz | exact host _ hxw |
      exact host _ hyz | exact host _ hyw | exact host _ hzw' |
      exact (edge_comm x y) ▸ hxyH | exact host _ hXZ | exact host _ hXW |
      exact (edge_comm y z) ▸ host _ hyz | exact (edge_comm y w) ▸ host _ hyw |
      exact (edge_comm z w) ▸ host _ hzw'
  have hCore : within S g.toFinset=core := tetraNamedSeed_induced hCanon hAll
  have hS : S=(faceVerts T)∪({x}:Finset ℕ) := by
    ext u
    simp [S,or_comm]
  have hC : faceEdges T⊆core := by
    rw [←hCore]
    intro e he
    obtain ⟨hG,h₁,h₂⟩ := Finset.mem_filter.mp (hSeed he)
    exact Finset.mem_filter.mpr ⟨hG,Finset.mem_insert_of_mem h₁,Finset.mem_insert_of_mem h₂⟩
  have hxKnown : ({x}:Finset ℕ)⊆advance P (faceVerts T) full := by
    apply Finset.singleton_subset_iff.mpr
    rw [←h.birthLog_enrolled P hHost hCanon hSeed]
    exact hXE
  have hKnown : S⊆advance P (faceVerts T) full := by
    rw [hS]
    exact Finset.union_subset (advance_extends P _ _) hxKnown
  refine ⟨?_,hCore,hC,hKnown,hS.symm ▸ actual_chronology_enlarge_initial_seen P h {x},?_⟩
  · have hN : x∉faceVerts T := hXI
    change (insert x (faceVerts T)).card=4
    rw [Finset.card_insert_of_not_mem hN,faceVerts_card]
  · rw [hS]
    apply actual_replay_clean_when_all_extra_edges_are_absorbed P (faceVerts T) {x} full (faceEdges T) core hC hxKnown
    · intro v hv hx b
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
      let q : Fin (firstIntroductions (faceVerts T) (timelineVisits P full)).length := ⟨j,hj⟩
      change L.label q∈({x}:Finset ℕ) at hx
      change edge (L.label q) (L.parent q b)∈core
      have hEq : L.label q=x := Finset.mem_singleton.mp hx
      have hSlot : L.parent q b∈L.backSlots (L.label q) := by
        rw [L.backSlots_at_birth]
        cases b <;> simp
      rw [hEq,hP,Finset.mem_insert,Finset.mem_singleton] at hSlot
      rw [hEq,←hCore]
      rcases hSlot with he|he
      · rw [he]
        exact enrolled_pair_in_within (host _ hxz) (by simp [S]) (by simp [S,hT])
      · rw [he]
        exact enrolled_pair_in_within (host _ hxw) (by simp [S]) (by simp [S,hT])
    · rw [h.extraSnapshot_eq P hHost hCanon hSeed,hOne]
      apply Finset.singleton_subset_iff.mpr
      rw [←hCore]
      exact enrolled_pair_in_within hxyH (by simp [S]) (by simp [S,hT])

end
end JSP960.TrueFourCycle

