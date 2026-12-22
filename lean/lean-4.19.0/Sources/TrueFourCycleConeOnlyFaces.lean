module

public import TrueFourCyclePreplantedPathCore
@[expose] public section

/-! A preplanted open path has no unlisted initial triangle.
For L ≥ 3 its link rim is a chordless cycle of length L+1; an
eligible face omitting the anchor therefore needs a new edge.
The length-two tetrahedron is the only exceptional core. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

def indexedRimAdj {L : ℕ} (i j : Fin (L+1)) : Prop :=
  i.val+1 = j.val ∨ j.val+1 = i.val ∨
    (i.val = 0 ∧ j.val = L) ∨ (i.val = L ∧ j.val = 0)

theorem indexedRimAdj_comm {L : ℕ} {i j : Fin (L+1)}
    (h : indexedRimAdj i j) : indexedRimAdj j i := by
  unfold indexedRimAdj at *
  tauto

private theorem sorted_indexedRim_triangle {L : ℕ} (hL : 3 ≤ L)
    {i j k : Fin (L+1)} (hij : i < j) (hjk : j < k)
    (h₁ : indexedRimAdj i j) (h₂ : indexedRimAdj j k) (h₃ : indexedRimAdj i k) : False := by
  change i.val < j.val at hij
  change j.val < k.val at hjk
  rcases h₃ with h|h|⟨h0,hK⟩|⟨hK,h0⟩
  · omega
  · omega
  · rcases h₁ with h1|h1|h1|h1 <;> rcases h₂ with h2|h2|h2|h2 <;> omega
  · omega

theorem indexedRim_triangle_impossible {L : ℕ} (hL : 3 ≤ L)
    {i j k : Fin (L+1)} (hne₁ : i ≠ j) (hne₂ : j ≠ k) (hne₃ : i ≠ k)
    (h₁ : indexedRimAdj i j) (h₂ : indexedRimAdj j k) (h₃ : indexedRimAdj i k) : False := by
  rcases lt_or_gt_of_ne hne₁ with hij|hji <;>
    rcases lt_or_gt_of_ne hne₂ with hjk|hkj <;>
    rcases lt_or_gt_of_ne hne₃ with hik|hki
  · exact sorted_indexedRim_triangle hL hij hjk h₁ h₂ h₃
  · exact (not_lt_of_ge (hij.trans hjk).le hki)
  · exact sorted_indexedRim_triangle hL hik hkj h₃ (indexedRimAdj_comm h₂) h₁
  · exact sorted_indexedRim_triangle hL hki hij (indexedRimAdj_comm h₃) h₁ (indexedRimAdj_comm h₂)
  · exact sorted_indexedRim_triangle hL hji hik (indexedRimAdj_comm h₁) h₃ h₂
  · exact sorted_indexedRim_triangle hL hjk hki h₂ (indexedRimAdj_comm h₃) (indexedRimAdj_comm h₁)
  · exact (not_lt_of_ge (hkj.trans hji).le hik)
  · exact sorted_indexedRim_triangle hL hkj hji (indexedRimAdj_comm h₂) (indexedRimAdj_comm h₁)
      (indexedRimAdj_comm h₃)

theorem preplanted_cone_edge_has_label {L : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ)
    {x y : ℕ} (hx : x ≠ v) (he : edge x y ∈ conePathCore v xs) :
    ∃ i, xs i = x := by
  unfold conePathCore at he
  rcases Finset.mem_insert.mp he with he|he
  · rcases edge_eq_iff.mp he with ⟨h, _⟩|⟨h,_⟩
    · exact ⟨0,h.symm⟩
    · exact ⟨Fin.last L,h.symm⟩
  · rcases Finset.mem_union.mp he with he|he
    · obtain ⟨i,_,he⟩ := Finset.mem_image.mp he
      rcases edge_eq_iff.mp he with ⟨h,_⟩|⟨_,h⟩
      · exact (hx h.symm).elim
      · exact ⟨i,h⟩
    · obtain ⟨k,_,he⟩ := Finset.mem_image.mp he
      rcases edge_eq_iff.mp he with ⟨h,_⟩|⟨_,h⟩
      · exact ⟨k.castSucc,h⟩
      · exact ⟨k.succ,h⟩

theorem preplanted_cone_non_anchor_edge_is_rim {L : ℕ}
    (a : ℕ) (xs : Fin (L+1) ↪ ℕ) (ha : ∀ i, a ≠ xs i)
    {i j : Fin (L+1)} (he : edge (xs i) (xs j) ∈ conePathCore a xs) :
    indexedRimAdj i j := by
  unfold conePathCore at he
  rcases Finset.mem_insert.mp he with he|he
  · rcases edge_eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · have hI := xs.injective h₁
      have hJ := xs.injective h₂
      exact Or.inr (Or.inr (Or.inl ⟨congrArg Fin.val hI,congrArg Fin.val hJ⟩))
    · have hI := xs.injective h₁
      have hJ := xs.injective h₂
      exact Or.inr (Or.inr (Or.inr ⟨congrArg Fin.val hI,congrArg Fin.val hJ⟩))
  · rcases Finset.mem_union.mp he with he|he
    · obtain ⟨k,_,he⟩ := Finset.mem_image.mp he
      rcases edge_eq_iff.mp he with ⟨hh,_⟩|⟨hh,_⟩
      · exact (ha _ hh).elim
      · exact (ha _ hh).elim
    · obtain ⟨k,_,he⟩ := Finset.mem_image.mp he
      rcases edge_eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · have hI : k.castSucc = i := xs.injective h₁
        have hJ : k.succ = j := xs.injective h₂
        subst i
        subst j
        exact Or.inl rfl
      · have hI : k.castSucc = j := xs.injective h₁
        have hJ : k.succ = i := xs.injective h₂
        subst i
        subst j
        exact Or.inr (Or.inl rfl)

theorem every_preplanted_long_path_face_meets_anchor
    {L : ℕ} (a : ℕ) (xs : Fin (L+1) ↪ ℕ) (ha : ∀ i, a ≠ xs i)
    (hL : 3 ≤ L) (T : Offer) (hFace : faceEdges T ⊆ conePathCore a xs) :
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
  have hn₁ : i ≠ j := fun he => T.ab.ne (hi.symm.trans ((congrArg xs he).trans hj))
  have hn₂ : j ≠ k := fun he => T.bc.ne (hj.symm.trans ((congrArg xs he).trans hk))
  have hn₃ : i ≠ k := fun he => (T.ab.trans T.bc).ne (hi.symm.trans ((congrArg xs he).trans hk))
  apply indexedRim_triangle_impossible hL hn₁ hn₂ hn₃ <;>
    apply preplanted_cone_non_anchor_edge_is_rim a xs ha <;>
    first | simpa only [hi,hj] using hab | simpa only [hj,hk] using hbc |
      simpa only [hi,hk] using hac

set_option maxHeartbeats 700000 in
theorem only_declared_path_faces_are_enabled
    {L : ℕ} (a : ℕ) (xs : Fin (L+1) ↪ ℕ) (ha : ∀ i, a ≠ xs i)
    (hL : 3 ≤ L) (T : Offer) (seed : Finset Edge) (hSeed : conePathSeed a xs ⊆ seed)
    (hFace : faceEdges T ⊆ conePathCore a xs) (hEn : enabled seed T = true) :
    ∃ j : Fin L, faceVerts T = {a,xs j.castSucc,xs j.succ} := by
  have hA := every_preplanted_long_path_face_meets_anchor a xs ha hL T hFace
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
  have hR := preplanted_cone_non_anchor_edge_is_rim a xs ha (i:=i) (j:=j) (by
    rwa [hi,hj])
  have hAdj (i j : Fin (L+1)) (h : i.val+1 = j.val) :
      ∃ k : Fin L, xs i = xs k.castSucc ∧ xs j = xs k.succ := by
    let k : Fin L := ⟨i.val,by have hj := j.isLt; omega⟩
    exact ⟨k,congrArg xs (Fin.ext rfl),congrArg xs (Fin.ext h.symm)⟩
  have hClosure : ¬ faceVerts T = {a,xs 0,xs (Fin.last L)} := by
    intro h
    have hT0 : edge a (xs 0) ∈ faceEdges T := edge_mem_faceEdges_iff.mpr
      ⟨h.symm ▸ (by simp),h.symm ▸ (by simp),ha 0⟩
    have hTL : edge a (xs (Fin.last L)) ∈ faceEdges T := edge_mem_faceEdges_iff.mpr
      ⟨h.symm ▸ (by simp),h.symm ▸ (by simp),ha (Fin.last L)⟩
    have hDiff : edge a (xs 0) ≠ edge a (xs (Fin.last L)) := by
      intro he
      rcases edge_eq_iff.mp he with ⟨_,he⟩|⟨he,_⟩
      · have heF : (0:Fin (L+1)) = Fin.last L := xs.injective he
        have hV := congrArg Fin.val heF
        change 0 = L at hV
        omega
      · exact ha _ he
    have hCard : 2 ≤ (faceEdges T ∩ seed).card :=
      Finset.one_lt_card.mpr ⟨_,Finset.mem_inter.mpr ⟨hT0,hSeed (by simp [conePathSeed])⟩,
        _,Finset.mem_inter.mpr ⟨hTL,hSeed (by simp [conePathSeed])⟩,hDiff⟩
    exact (not_lt_of_ge hCard) (of_decide_eq_true hEn)
  rcases hR with h|h|⟨hI,hJ⟩|⟨hI,hJ⟩
  · obtain ⟨k,hI,hJ⟩ := hAdj i j h
    exact ⟨k,by rw [hT,←hI,←hJ,hi,hj]⟩
  · obtain ⟨k,hJ,hI⟩ := hAdj j i h
    exact ⟨k,by rw [hT,←hI,←hJ,hi,hj]; ext z; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto⟩
  · have hi0 : i = 0 := Fin.ext hI
    have hjL : j = Fin.last L := Fin.ext hJ
    exact (hClosure (by rw [hT,←hi,←hj,hi0,hjL])).elim
  · have hiL : i = Fin.last L := Fin.ext hI
    have hj0 : j = 0 := Fin.ext hJ
    exact (hClosure (by rw [hT,←hi,←hj,hiL,hj0]; ext z; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)).elim

end
end JSP960.TrueFourCycle
