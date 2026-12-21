module

public import BookPrivateCavityBFLForwardNoiseTail
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

theorem bflNoise_free_card (s : LadderState) (hs : LadderGood s) :
    (Finset.univ \ bflNoiseRoots s).card=s.last-1 := by
  have hI : (bflNoiseRoots s).map Fin.valEmbedding=Finset.range 2 := by
    ext i
    simp only [bflNoiseRoots,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
      Fin.valEmbedding_apply,Finset.mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      omega
    · intro hi
      exact ⟨⟨i,by have H:=hs.1; omega⟩,by change i≤1; omega,rfl⟩
  have hC := congrArg Finset.card hI
  rw [Finset.card_map,Finset.card_range] at hC
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hC]
  omega

/-- Every killed ladder has a free template label on a triangle vertex,
since an actual ladder has no tested edge among its two original roots. -/
theorem bflNoise_killed_copy_pin (s : LadderState) (hs : LadderGood s)
    (hRoot : ∀ e∈s.edges,1<e.2) {N : ℕ} (a b : Fin N)
    (g : Graph) (hnd : g.Nodup) (t : Offer) (f : Fin (s.last+1)→Fin N)
    (hLive : f∈ladderLiveRoster s hs.1 N a b g)
    (hDead : f∉ladderLiveRoster s hs.1 N a b (removeOffer g t)) :
    ∃ pin : Fin (s.last+1), 1<pin.val ∧ f pin∈truncatedOfferVerts N t ∧
      f∈liveRootedExtensions (bflNoisePinRoster s hs a b pin (f pin)) (bflTestEdges s) g := by
  classical
  have HL := Finset.mem_filter.mp (show f∈liveRootedExtensions _ _ g from hLive)
  have hHit : ∃ e∈bflTestEdges s f,e∈t.edges := by
    by_contra! h
    apply hDead
    exact Finset.mem_filter.mpr ⟨HL.1,fun e he =>
      (removed_edge_mem_iff g hnd t e).mpr ⟨HL.2 e he,h e he⟩⟩
  obtain ⟨e,he,hTe⟩ := hHit
  rw [← bflNoise_test_eq s hs] at he
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
  have hpd := hRoot _ (Finset.mem_filter.mp hp).2
  have H := (edge_endpoints_mem (faceVerts t)).mp (face_edge_endpoints (mem_faceEdges.mpr hTe))
  refine ⟨p.2,hpd,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.2⟩,Finset.mem_filter.mpr ?_⟩
  exact ⟨Finset.mem_filter.mpr ⟨HL.1,rfl⟩,HL.2⟩

set_option maxHeartbeats 1000000 in
theorem bflNoise_actual_deletion_jump (s : LadderState) (hs : LadderGood s)
    (hRoot : ∀ e∈s.edges,1<e.2) {N : ℕ} (a b : Fin N)
    (g : Graph) (hnd : g.Nodup) (t : Offer) (B : ℝ) (hB : 0≤B)
    (hPin : ∀ (pin : Fin (s.last+1)) (tip : Fin N),1<pin.val → tip∈truncatedOfferVerts N t →
      rootedExtCount (bflNoisePinRoster s hs a b pin tip) (bflTestEdges s) g≤B) :
    let R := bflEmbeddingRoster s hs.1 N a b;
    let S := bflTestEdges s;
    0≤rootedExtLoss R S g t ∧ rootedExtLoss R S g t≤3*(s.last-1:ℕ)*B := by
  classical
  dsimp only
  let L := ladderLiveRoster s hs.1 N a b g
  let V := ladderLiveRoster s hs.1 N a b (removeOffer g t)
  let P := (Finset.univ \ bflNoiseRoots s).product (truncatedOfferVerts N t)
  let C (u : Fin (s.last+1)×Fin N) :=
    liveRootedExtensions (bflNoisePinRoster s hs a b u.1 u.2) (bflTestEdges s) g
  have hSub : V⊆L := by
    intro f hf
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨ha,fun e he => mem_of_mem_remove (hb e he)⟩
  have hCover : L \ V⊆P.biUnion C := by
    intro f hf
    obtain ⟨hL,hV⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨i,hi,hT,hf⟩ := bflNoise_killed_copy_pin s hs hRoot a b g hnd t f hL hV
    refine Finset.mem_biUnion.mpr ⟨(i,f i),Finset.mem_product.mpr ⟨?_,hT⟩,hf⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (not_le_of_gt hi) ((Finset.mem_filter.mp h).2)⟩
  have hC := (Finset.card_le_card hCover).trans Finset.card_biUnion_le
  have hCr : ((L \ V).card:ℝ)≤∑ p∈P, ((C p).card:ℝ) := by exact_mod_cast hC
  have hU : ∑ p∈P, ((C p).card:ℝ)≤P.card*B := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hi,hT⟩ := Finset.mem_product.mp hp
    have H := (Finset.mem_sdiff.mp hi).2
    have hFree : 1<p.1.val := by
      by_contra! h
      exact H (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact hPin _ _ hFree hT
  have hCard : ((P.card:ℕ):ℝ)≤3*((s.last-1:ℕ):ℝ) := by
    dsimp [P]
    rw [Finset.card_product,bflNoise_free_card s hs]
    exact_mod_cast (by
      rw [Nat.mul_comm 3]
      exact Nat.mul_le_mul_left (s.last-1) (card_truncatedOfferVerts N t))
  change 0≤((L.card:ℕ):ℝ)-((V.card:ℕ):ℝ) ∧
    ((L.card:ℕ):ℝ)-((V.card:ℕ):ℝ)≤3*((s.last-1:ℕ):ℝ)*B
  rw [← Nat.cast_sub (Finset.card_le_card hSub),← Finset.card_sdiff_of_subset hSub]
  exact ⟨Nat.cast_nonneg _,hCr.trans (hU.trans (mul_le_mul_of_nonneg_right hCard hB))⟩

end JSP960.BookPrivateCavity

