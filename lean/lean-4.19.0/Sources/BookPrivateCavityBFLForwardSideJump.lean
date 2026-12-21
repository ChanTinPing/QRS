module

public import BookPrivateCavityBFLForwardSideGuardedMoment
public import BookPrivateCavityWheelTraceBridge
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

noncomputable def sideCoreRoster {k N : ℕ} (F : ForwardSideFan k)
    (root : ℕ→Fin N) : Finset (Fin (k+1)→Fin N) := by
  classical
  exact Finset.univ.filter (fun f =>
    Set.InjOn (fun i => (sideAssignment F root f i).val) (F.vertices Finset.univ))

theorem sidePinnedRoster_eq_filter {k N : ℕ} (F : ForwardSideFan k) (root : ℕ→Fin N)
    (pin : Fin (k+1)) (tip : Fin N) :
    sidePinnedRoster F root pin tip = (sideCoreRoster F root).filter (fun f => f pin=tip) := by
  classical
  ext f
  simp [sidePinnedRoster,sideCoreRoster,and_comm]

theorem ForwardSideFan.edge_has_free_endpoint {k : ℕ} (F : ForwardSideFan k) (e : Edge)
    (he : e∈F.edges) : ∃ i : Fin (k+1), F.label i=e.1 ∨ F.label i=e.2 := by
  have hEnd (a b : ℕ) : endpointOf (edge a b) b := by rw [edge_comm]; exact spoke_endpoint _ _
  rcases Finset.mem_union.mp he with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      refine ⟨i,?_⟩
      exact (hEnd _ _).elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      refine ⟨i,?_⟩
      exact (hEnd _ _).elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  · obtain rfl := Finset.mem_singleton.mp h
    refine ⟨Fin.last k,?_⟩
    exact (spoke_endpoint _ _).elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

noncomputable def truncatedOfferVerts (N : ℕ) (t : Offer) : Finset (Fin N) :=
  Finset.univ.filter (fun j => j.val∈faceVerts t)

theorem card_truncatedOfferVerts (N : ℕ) (t : Offer) :
    (truncatedOfferVerts N t).card≤3 := by
  have hImage : (truncatedOfferVerts N t).image Fin.val ⊆ faceVerts t := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp hv).2
  have h := Finset.card_le_card hImage
  rw [Finset.card_image_of_injective _ Fin.val_injective,faceVerts_card] at h
  exact h

/-- If a real deletion destroys a side copy, one of the copy's free
labels must take one of the selected triangle's three vertices. -/
theorem killed_side_copy_has_pin {k N : ℕ} (F : ForwardSideFan k) (root : ℕ→Fin N)
    (g : Graph) (hNg : g.Nodup) (t : Offer) (f : Fin (k+1)→Fin N)
    (hLive : f ∈ liveRootedExtensions (sideCoreRoster F root) (sideImageTests F root) g)
    (hDead : f ∉ liveRootedExtensions (sideCoreRoster F root) (sideImageTests F root) (removeOffer g t)) :
    ∃ i : Fin (k+1), f i∈truncatedOfferVerts N t ∧
      f∈liveRootedExtensions (sidePinnedRoster F root i (f i)) (sideImageTests F root) g := by
  classical
  have hLive' := Finset.mem_filter.mp hLive
  have hHit : ∃ e∈sideImageTests F root f, e∈t.edges := by
    by_contra! h
    apply hDead
    exact Finset.mem_filter.mpr ⟨hLive'.1,fun e he =>
      (removed_edge_mem_iff g hNg t e).mpr ⟨hLive'.2 e he,h e he⟩⟩
  obtain ⟨e,he,hTe⟩ := hHit
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i,hi | hi⟩ := F.edge_has_free_endpoint a ha
  · have hV := face_edge_endpoints (mem_faceEdges.mpr hTe)
    have hE := (edge_endpoints_mem (faceVerts t)).mp hV
    have hI : (f i).val∈faceVerts t := by
      have h := hE.1
      simpa only [← hi,sideAssignment_free] using h
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI⟩,?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨by rw [sidePinnedRoster_eq_filter]; exact Finset.mem_filter.mpr ⟨hLive'.1,rfl⟩,hLive'.2⟩
  · have hV := face_edge_endpoints (mem_faceEdges.mpr hTe)
    have hE := (edge_endpoints_mem (faceVerts t)).mp hV
    have hI : (f i).val∈faceVerts t := by
      have h := hE.2
      simpa only [← hi,sideAssignment_free] using h
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI⟩,?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨by rw [sidePinnedRoster_eq_filter]; exact Finset.mem_filter.mpr ⟨hLive'.1,rfl⟩,hLive'.2⟩

theorem side_actual_deletion_jump_bound {k N : ℕ} (F : ForwardSideFan k) (root : ℕ→Fin N)
    (g : Graph) (hNg : g.Nodup) (t : Offer) (B : ℝ) (hB : 0≤B)
    (hPins : ∀ (i : Fin (k+1)) (tip : Fin N), tip∈truncatedOfferVerts N t →
      rootedExtCount (sidePinnedRoster F root i tip) (sideImageTests F root) g≤B) :
    rootedExtCount (sideCoreRoster F root) (sideImageTests F root) g -
      rootedExtCount (sideCoreRoster F root) (sideImageTests F root) (removeOffer g t) ≤
      3*((k+1:ℕ):ℝ)*B := by
  classical
  let L := liveRootedExtensions (sideCoreRoster F root) (sideImageTests F root) g
  let R := liveRootedExtensions (sideCoreRoster F root) (sideImageTests F root) (removeOffer g t)
  let pins := (Finset.univ : Finset (Fin (k+1))).product (truncatedOfferVerts N t)
  let C (v : Fin (k+1) × Fin N) :=
    liveRootedExtensions (sidePinnedRoster F root v.1 v.2) (sideImageTests F root) g
  have hSub : R⊆L := by
    intro f hf
    obtain ⟨ha,hf'⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨ha,fun e he => mem_of_mem_remove (hf' e he)⟩
  have hCover : L \ R ⊆ pins.biUnion C := by
    intro f hf
    obtain ⟨hf',hn⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨i,hi,hlive⟩ := killed_side_copy_has_pin F root g hNg t f hf' hn
    exact Finset.mem_biUnion.mpr
      ⟨(i,f i),Finset.mem_product.mpr ⟨Finset.mem_univ _,hi⟩,hlive⟩
  have hC := (Finset.card_le_card hCover).trans (Finset.card_biUnion_le)
  have hCr : ((L \ R).card:ℝ)≤∑ v∈pins, ((C v).card:ℝ) := by exact_mod_cast hC
  have hp : ((pins.card:ℕ):ℝ) ≤ 3*((k+1:ℕ):ℝ) := by
    dsimp [pins]
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
    exact_mod_cast (by simpa [Nat.mul_comm] using
      Nat.mul_le_mul_left (k+1) (card_truncatedOfferVerts N t) : (k+1)*(truncatedOfferVerts N t).card≤3*(k+1))
  change (L.card:ℝ)-(R.card:ℝ) ≤ _
  rw [← Nat.cast_sub (Finset.card_le_card hSub),← Finset.card_sdiff_of_subset hSub]
  calc
    _ ≤ _ := hCr
    _ ≤ ∑ v∈pins,B := Finset.sum_le_sum fun v hv => hPins v.1 v.2 (Finset.mem_product.mp hv).2
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp hB

end JSP960.BookPrivateCavity

