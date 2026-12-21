module

public import TrueFourCycleRestoreActualExcessInputs
public import TrueFourCycleRestoreDoubleDiagonal
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity.SameM
open scoped Classical
noncomputable section

theorem restore_packet_of_host_covers_all {n : ℕ} (a b c d : Fin n)
    (all : Finset Offer) (g : Graph) (F : Finset Edge)
    (hF : restoreRimSeed g a b c d=F) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hBound : ∀ e∈g.toFinset,e.2<n) (D η : ℝ)
    (hPrice : BannedPrivateUpper g (restoreExternalSuffix a b c d all g)
      (nativeTerminalDepth n) (nativeTerminalDepth n) D η 48) :
    let P := restoreRimPacketOfHost a b c d all g F hF hCanon hBound D η hPrice
    ∀ e : HostEdge g,e.val∈restoreRimSeed g a b c d ↔ ∃ j,P.edges j=e := by
  intro P e
  constructor
  · intro he
    let enum : Fin F.card ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
    let u : ↥F := ⟨e.val,hF ▸ he⟩
    refine ⟨enum.symm u,Subtype.ext ?_⟩
    change (enum (enum.symm u)).val=e.val
    rw [Equiv.apply_symm_apply]
  · rintro ⟨j,rfl⟩
    exact P.edge_inside j

theorem restore_seed_eq_literal_mask {n : ℕ} (v : HigherOffTuple n)
    (g : Graph) (hCanon : Canonical g) :
    restoreRimSeed g v.1 v.2.1 v.2.2.1 v.2.2.2 =
      (higherOffNativeCell g v).image (higherOffSixEdges v) :=
  (higher_off_induced_cell_exact g v hCanon).symm

theorem restore_one_diagonal_full_support_bounds {n : ℕ} (v : HigherOffTuple n) (g : Graph)
    (hCanon : Canonical g) (i : Fin 6) (hi : higherOffSixEdges v i∉g)
    (T : Offer) (hTE : Eligible g T)
    (hTI : nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2 T=true) :
    let F := restoreRimSeed g v.1 v.2.1 v.2.2.1 v.2.2.2
    3≤F.card ∧ F.card≤5 := by
  intro F
  have hT := restore_internal_verts_subset _ _ _ _ T hTI
  have hTF : faceEdges T⊆F := by
    intro e he
    change e∈JSP960.BookJointSurvival.within (higherOffSeen v) g.toFinset
    unfold JSP960.BookJointSurvival.within
    have hV := restore_internal_endpoints (mem_faceEdges.mp he)
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (eligible_iff_edges.mp hTE e (mem_faceEdges.mp he)),
      hT hV.1,hT hV.2⟩
  have hLo := card_le_card hTF
  rw [faceEdges_card] at hLo
  refine ⟨hLo,?_⟩
  have hB : higherOffNativeCell g v⊆(univ : Finset (Fin 6)).erase i := by
    intro j h
    exact mem_erase.mpr ⟨fun hEq=>hi (List.mem_toFinset.mp (hEq ▸ (mem_filter.mp h).2)),mem_univ j⟩
  have hE : ((univ:Finset (Fin 6)).erase i).card=5 := by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  change (restoreRimSeed g _ _ _ _).card≤5
  rw [restore_seed_eq_literal_mask v g hCanon,←hE]
  exact card_image_le.trans (card_le_card hB)

end
end JSP960.TrueFourCycle
