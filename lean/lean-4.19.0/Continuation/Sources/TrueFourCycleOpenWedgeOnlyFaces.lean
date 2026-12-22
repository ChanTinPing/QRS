module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleConeOnlyFaces
@[expose] public section
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

theorem virtual_open_rim_adj {L : ℕ} (a : ℕ) (xs : Fin (L+1)↪ℕ) (ha : ∀ i,a≠xs i)
    {i j : Fin (L+1)} {T : Offer} (hNo : conePathClosure xs∉faceEdges T)
    (hFace : edge (xs i) (xs j)∈faceEdges T)
    (hCore : edge (xs i) (xs j)∈conePathCore a xs) :
    i.val+1=j.val ∨ j.val+1=i.val := by
  rcases preplanted_cone_non_anchor_edge_is_rim a xs ha hCore with h|h|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl h
  · exact Or.inr h
  · have hI : i=0 := Fin.ext h₁
    have hJ : j=Fin.last L := Fin.ext h₂
    exact (hNo (by simpa only [hI,hJ,conePathClosure] using hFace)).elim
  · have hI : i=Fin.last L := Fin.ext h₁
    have hJ : j=0 := Fin.ext h₂
    exact (hNo (by simpa only [hI,hJ,conePathClosure,edge_comm] using hFace)).elim

theorem every_virtual_open_path_face_meets_anchor
    {L : ℕ} (a : ℕ) (xs : Fin (L+1) ↪ ℕ) (ha : ∀ i, a ≠ xs i)
    (T : Offer) (hFace : faceEdges T ⊆ conePathCore a xs)
    (hNo : conePathClosure xs ∉ faceEdges T) :
    a ∈ faceVerts T := by
  by_contra hN
  have hA : T.a ≠ a := fun h => hN (mem_faceVerts.mpr (Or.inl h.symm))
  have hB : T.b ≠ a := fun h => hN (mem_faceVerts.mpr (Or.inr (Or.inl h.symm)))
  have hC : T.c ≠ a := fun h => hN (mem_faceVerts.mpr (Or.inr (Or.inr h.symm)))
  have hab : edge T.a T.b ∈ conePathCore a xs := hFace (by
    rw [edge_of_le T.ab.le]
    simp [mem_faceEdges,Offer.edges])
  have hbc : edge T.b T.c ∈ conePathCore a xs := hFace (by
    rw [edge_of_le T.bc.le]
    simp [mem_faceEdges,Offer.edges])
  have hac : edge T.a T.c ∈ conePathCore a xs := hFace (by
    rw [edge_of_le (T.ab.trans T.bc).le]
    simp [mem_faceEdges,Offer.edges])
  obtain ⟨i,hi⟩ := preplanted_cone_edge_has_label a xs hA hab
  obtain ⟨j,hj⟩ := preplanted_cone_edge_has_label a xs hB hbc
  obtain ⟨k,hk⟩ := preplanted_cone_edge_has_label a xs hC ((edge_comm _ _).symm ▸ hbc)
  have hAB : edge T.a T.b∈faceEdges T := by
    rw [edge_of_le T.ab.le]
    simp [mem_faceEdges,Offer.edges]
  have hBC : edge T.b T.c∈faceEdges T := by
    rw [edge_of_le T.bc.le]
    simp [mem_faceEdges,Offer.edges]
  have hAC : edge T.a T.c∈faceEdges T := by
    rw [edge_of_le (T.ab.trans T.bc).le]
    simp [mem_faceEdges,Offer.edges]
  have h₁ := virtual_open_rim_adj a xs ha (i:=i) (j:=j) hNo (by simpa only [hi,hj] using hAB) 
    (by simpa only [hi,hj] using hab)
  have h₂ := virtual_open_rim_adj a xs ha (i:=j) (j:=k) hNo (by simpa only [hj,hk] using hBC)
    (by simpa only [hj,hk] using hbc)
  have h₃ := virtual_open_rim_adj a xs ha (i:=i) (j:=k) hNo (by simpa only [hi,hk] using hAC)
    (by simpa only [hi,hk] using hac)
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃ <;> omega

set_option maxHeartbeats 700000 in
theorem only_declared_faces_contain_no_fake_closure
    {L : ℕ} (a : ℕ) (xs : Fin (L+1) ↪ ℕ) (ha : ∀ i, a ≠ xs i)
    (T : Offer) (hFace : faceEdges T ⊆ conePathCore a xs)
    (hNo : conePathClosure xs ∉ faceEdges T) :
    ∃ j : Fin L, faceVerts T = {a,xs j.castSucc,xs j.succ} := by
  have hA := every_virtual_open_path_face_meets_anchor a xs ha T hFace hNo
  have hNotEmpty : ((faceVerts T) \ {a}).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hA),faceVerts_card,Finset.card_singleton]
    decide
  obtain ⟨x,hx⟩ := hNotEmpty
  obtain ⟨hxT,hxa⟩ := Finset.mem_sdiff.mp hx
  have hxa : x ≠ a := fun h => hxa (Finset.mem_singleton.mpr h)
  obtain ⟨y,hyT,hya,hyx,hT⟩ := third_vertex hA hxT hxa.symm
  have hxyF : edge x y ∈ conePathCore a xs := hFace (edge_mem_faceEdges_iff.mpr ⟨hxT,hyT,hyx.symm⟩)
  obtain ⟨i,hi⟩ := preplanted_cone_edge_has_label a xs hxa hxyF
  obtain ⟨j,hj⟩ := preplanted_cone_edge_has_label a xs hya (by rwa [edge_comm])
  have hXY : edge (xs i) (xs j)∈faceEdges T := by
    rw [hi,hj]
    exact edge_mem_faceEdges_iff.mpr ⟨hxT,hyT,hyx.symm⟩
  have hR := virtual_open_rim_adj a xs ha hNo hXY (by rwa [hi,hj])
  have hAdj (i j : Fin (L+1)) (h : i.val+1 = j.val) :
      ∃ k : Fin L, xs i = xs k.castSucc ∧ xs j = xs k.succ := by
    let k : Fin L := ⟨i.val,by have hj := j.isLt; omega⟩
    exact ⟨k,congrArg xs (Fin.ext rfl),congrArg xs (Fin.ext h.symm)⟩
  rcases hR with h|h
  · obtain ⟨k,hI,hJ⟩ := hAdj i j h
    exact ⟨k,by rw [hT,←hI,←hJ,hi,hj]⟩
  · obtain ⟨k,hJ,hI⟩ := hAdj j i h
    exact ⟨k,by rw [hT,←hI,←hJ,hi,hj]; ext z; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto⟩

end
end JSP960.TrueFourCycle
