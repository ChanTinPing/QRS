module

public import CriticalQueryTrueResidualForestNativeCorePoissonPacket
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem forest_chordless_support_closed_split (G : SimpleGraph V) (F A B : Finset V)
    (hCore : forestChordlessCycleSupport G F) (hF : F⊆A∪B)
    (hCross : ∀ a∈A,∀ b∈B,¬G.Adj a b) :
    F⊆A ∨ F⊆B := by
  classical
  by_cases h : ∃ x∈F,x∈A
  · left
    obtain ⟨m,hm,e,hA,hC,he⟩ := hCore
    let Q := univ.filter (fun i : Fin (m+1)=>e i∈A)
    have hQ : Q.Nonempty := by
      obtain ⟨x,hx,hxA⟩ := h
      rw [←he] at hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hxA⟩⟩
    have hNext (i : Fin (m+1)) (hi : i∈Q) : i+1∈Q := by
      have hF' : e (i+1)∈F := he ▸ mem_image.mpr ⟨i+1,mem_univ _,rfl⟩
      rcases mem_union.mp (hF hF') with h'|h'
      · exact mem_filter.mpr ⟨mem_univ _,h'⟩
      · exact (hCross (e i) (mem_filter.mp hi).2 (e (i+1)) h' (hA i)).elim
    have hAll := forest_fin_cycle_nonempty_closed (m+1) Q hQ hNext
    intro x hx
    rw [←he] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' : i∈Q := hAll.symm ▸ mem_univ i
    exact (mem_filter.mp hi').2
  · right
    intro x hx
    exact (mem_union.mp (hF hx)).resolve_left (fun hA=>h ⟨x,hx,hA⟩)

theorem forest_planted_closed_core_lists (G : SimpleGraph V) [DecidableRel G.Adj]
    (U S : Finset V) (seed : List V) (hSeed : seed.Nodup) (hSeedS : seed.toFinset⊆S) (hS : S⊆U)
    {F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (forestPlantedFIFOState U seed) ys F)
    (hEmpty : active F.queue=[]) (K : Finset ℕ) (C : Finset (Finset V))
    (hC : ∀ D∈forestCoreCatalogLengths G K,D⊆F.processed→D∈C)
    (hPlanted : ∀ D∈C,D⊆seed.toFinset) :
    (∀D∈forestCoreCatalogLengths G K,D⊆S→D∈C) ↔
    ∀ D∈(forestCoreCatalogLengths G K).filter (fun D=>D⊆F.unseen),¬D⊆S∩F.unseen := by
  obtain ⟨hCover,hCross,hUnseen⟩ := forest_planted_fifo_closed G U S seed hSeed hSeedS hS h hEmpty
  constructor
  · intro H D hD hD'
    have hDS := hD'.trans inter_subset_left
    have hDC := H D (mem_filter.mp hD).1 hDS
    have hDseed := hPlanted D hDC
    obtain ⟨m,hm,e,hA,hC',he⟩ := (mem_filter.mp ((mem_filter.mp hD).1)).2.2
    have hi : e 0∈D := he ▸ mem_image.mpr ⟨0,mem_univ _,rfl⟩
    exact (mem_sdiff.mp (hUnseen ((mem_filter.mp hD).2 hi))).2 (hDseed hi)
  · intro H D hD hDS
    have hDsub : D⊆F.processed∪(S∩F.unseen) := by
      intro x hx
      rcases mem_union.mp (hCover (hDS hx)) with h'|h'
      · exact mem_union_left _ h'
      · exact mem_union_right _ (mem_inter.mpr ⟨hDS hx,h'⟩)
    rcases forest_chordless_support_closed_split G D F.processed (S∩F.unseen)
      ((mem_filter.mp hD).2.2) hDsub hCross with h'|h'
    · exact hC D hD h'
    · exact (H D (mem_filter.mpr ⟨hD,h'.trans inter_subset_right⟩) h').elim

theorem forest_native_census_janossy_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (U S : Finset V) (seed : List V) (hSeed : seed.Nodup) (hSeedS : seed.toFinset⊆S) (hS : S⊆U)
    {F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (forestPlantedFIFOState U seed) ys F)
    (hEmpty : active F.queue=[]) (K : Finset ℕ) (C : Finset (Finset V))
    (hC : ∀ D∈forestCoreCatalogLengths G K,D⊆F.processed→D∈C)
    (hPlanted : ∀ D∈C,D⊆seed.toFinset) :
    let k := S.card
    let H := seed.toFinset∪trueFIFOTracePositive ys
    let Q := (forestCoreCatalogLengths G K).filter (fun D=>D⊆F.unseen)
    sliceMean U k (fun X=>if (seed.toFinset⊆X ∧ TrueBFSRun G X (forestPlantedFIFOState U seed) ys F)
      ∧ (∀D∈forestCoreCatalogLengths G K,D⊆X→D∈C) then 1 else 0) =
      ((F.unseen.powersetCard (k-H.card)).card:ℝ)/(U.powersetCard k).card *
        sliceMean F.unseen (k-H.card) (forestSliceNoCore Q) := by
  classical
  let B := U\F.unseen
  let Q := (forestCoreCatalogLengths G K).filter (fun D=>D⊆F.unseen)
  have hE := forest_planted_fifo_closed_atom_mass G U S seed h hSeedS hS (forestSliceNoCore Q)
  dsimp only at hE ⊢
  rw [←hE]
  unfold sliceMean
  congr 1
  apply sum_congr rfl
  intro X hX
  have hXU := (mem_powersetCard.mp hX).1
  have hDel : X\B=X∩F.unseen := by
    ext z
    simp only [B,mem_sdiff,mem_inter]
    constructor
    · rintro ⟨hz,hz'⟩
      exact ⟨hz,by by_contra H; exact hz' ⟨hXU hz,H⟩⟩
    · rintro ⟨hz,hz'⟩
      exact ⟨hz,fun h=>h.2 hz'⟩
  by_cases hGood : seed.toFinset⊆X ∧ TrueBFSRun G X (forestPlantedFIFOState U seed) ys F
  · have he := forest_planted_closed_core_lists G U X seed hSeed hGood.1 hXU
      hGood.2 hEmpty K C hC hPlanted
    change _ = if _ then forestSliceNoCore Q (X\B) else 0
    simp only [hGood,true_and,ite_true,hDel,forestSliceNoCore]
    by_cases hh : ∀D∈forestCoreCatalogLengths G K,D⊆X→D∈C
    · rw [ite_eq_left hh,ite_eq_left (he.mp hh)]
    · rw [ite_eq_right hh,ite_eq_right (fun H=>hh (he.mpr H))]
  · simp [hGood]

#print axioms forest_native_census_janossy_exact
#print axioms forest_planted_closed_core_lists
end
end JSP960.CriticalQuery.FixedSample
