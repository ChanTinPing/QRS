module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWSupportProfile
public import CriticalQueryActualLateNativeReferenceForestAtomPGWSupport
public import CriticalQueryActualLateNativeCyclicPGWAssemblyAtom
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable
open scoped Classical
noncomputable section

def nativePGWVisibleLengthProfile (r L : ℕ) (C : NativeLabelledCycleBlock r) (i : Fin L) : ℕ :=
  ((forestCoreCatalogLengths (nativeGraphOfPairs C.2) (nativePGWCatalog L)).filter
    (fun F=>F.card=i.val+4)).card

theorem native_pgw_seed_list_exact_count {r L : ℕ} (u : Fin L→Option (Fin r)) (i : Fin L) :
    (nativeCyclicCanonicalSeedList u).count (i.val+4)=((u i).map Fin.val).getD 0 := by
  unfold nativeCyclicCanonicalSeedList
  rw [List.count_flatten,List.map_ofFn,List.sum_ofFn]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    have hVal : j.val≠i.val := by
      intro h
      exact hji (Fin.ext (by omega))
    simp [List.count_replicate,hVal]
  · simp

theorem native_pgw_iso_catalog_histogram {V U : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] (G : SimpleGraph V) (H : SimpleGraph U) (e : G≃g H)
    (K : Finset ℕ) (l : ℕ) :
    ((forestCoreCatalogLengths H K).filter (fun C=>C.card=l)).card=
      ((forestCoreCatalogLengths G K).filter (fun C=>C.card=l)).card := by
  let f := (Finset.mapEmbedding e.toEquiv.toEmbedding).toEmbedding
  have hE : (forestCoreCatalogLengths H K).filter (fun C=>C.card=l) =
      ((forestCoreCatalogLengths G K).filter (fun C=>C.card=l)).map f := by
    ext C
    let D := C.map e.symm.toEquiv.toEmbedding
    have hd : f D=C := by
      unfold f D
      change (C.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding=C
      ext x
      simp only [mem_map]
      constructor
      · rintro ⟨y,⟨x',hx',hxy⟩,hyx⟩
        have h' : x'=x := by rw [←hyx,←hxy]; exact (e.toEquiv.apply_symm_apply x').symm
        exact h' ▸ hx'
      · intro hx
        exact ⟨e.symm x,⟨x,hx,rfl⟩,e.toEquiv.apply_symm_apply x⟩
    have hCard (F : Finset V) : (f F).card=F.card := card_map _
    have hCat (F : Finset V) : F∈forestCoreCatalogLengths G K ↔f F∈forestCoreCatalogLengths H K :=
      forest_chordless_catalog_iso_iff G H e K F
    constructor
    · intro hc
      obtain ⟨hC,hN⟩ := mem_filter.mp hc
      refine mem_map.mpr ⟨D,mem_filter.mpr ⟨(hCat D).mpr (hd ▸ hC),?_⟩,hd⟩
      rw [←hCard D,hd,hN]
    · intro h
      obtain ⟨F,hF,he⟩ := mem_map.mp h
      obtain ⟨hC,hN⟩ := mem_filter.mp hF
      exact mem_filter.mpr ⟨he ▸ (hCat F).mp hC,by rw [←he,hCard,hN]⟩
  rw [hE,card_map]

theorem native_pgw_canvas_profile {r W T L : ℕ}
    (u : Fin L→Option (Fin r)) (w : Path (Option (Fin (W+3))) T)
    (h : nativeCyclicCanonicalForestLegal r W T (nativeCyclicCanonicalSeedList u).sum w)
    (σ : Equiv.Perm (Fin r)) (C : NativeLabelledCycleBlock r)
    (hC : nativeCyclicCanvasOptionKey (forestPlantedCoreCanvasPerm (forestPlantedCoreCanvas r W T
      (nativeCyclicCanonicalSeedPairs 0 (nativeCyclicCanonicalSeedList u)) (nativeCyclicCanonicalSeedList u).sum w) σ)
      =some C) (i : Fin L) :
    nativePGWVisibleLengthProfile r L C i=((u i).map Fin.val).getD 0 := by
  let ls := nativeCyclicCanonicalSeedList u
  let D := forestPlantedOrdinalFromTape ls.sum W T w
  have hR : D.known≤r := h.2.2.1
  obtain ⟨hP,hU⟩ := native_pgw_clean_frame_parent ls.sum W T w h.1
  let E := finiteOrdinalPairs r (nativePGWDecoratedNatPairs ls D)
  let F := E.image (Prod.map σ σ)
  have hEq : C=nativeCycleKeyFromPairs r F := by
    change nativeCyclicCanvasOptionKey (forestPlantedCoreCanvasPerm
      (if hr : D.known≤r then nativeCanvasLift hr (forestPlantedDecoratedOrdinalPairs
        (nativeCyclicCanonicalSeedPairs 0 ls) D) else none) σ)=some C at hC
    rw [dite_eq_left hR] at hC
    unfold nativeCanvasLift forestPlantedCoreCanvasPerm nativeCyclicCanvasOptionKey at hC
    rw [native_pgw_lift_decoration_exact r ls D hR hP] at hC
    exact (Option.some.inj hC).symm
  have hLs := native_pgw_seed_lengths_exact u
  rw [hEq]
  unfold nativePGWVisibleLengthProfile
  change ((forestCoreCatalogLengths (nativeGraphOfPairs F) (nativePGWCatalog L)).filter
    (fun C=>C.card=i.val+4)).card=_
  rw [native_pgw_iso_catalog_histogram _ _ (nativeGraphOfPairsRelabel E σ)]
  unfold E
  rw [native_pgw_exact_catalog_supports r (nativePGWCatalog L) ls D hR hLs hP hU]
  rw [native_pgw_seed_support_histogram r 0 ls (by simpa using hP.1.trans hR)
    (fun l hl=>by have hh := (hLs l hl).1; omega)]
  exact native_pgw_seed_list_exact_count u i

theorem native_pgw_kernel_recovers_profile {r W T L : ℕ} (μ : ℝ) (hμ : 0≤μ)
    (u : Fin L→Option (Fin r)) (C : NativeLabelledCycleBlock r)
    (hp : 0<(nativeCyclicCanonicalPgwKernel r W T L μ hμ u).mass (some C)) :
    ∀ i,∃ j : Fin r,u i=some j ∧ nativePGWVisibleLengthProfile r L C i=j.val := by
  unfold nativeCyclicCanonicalPgwKernel at hp
  by_cases hL : nativeCyclicCanonicalSeedLegal u T
  · rw [ite_eq_left hL] at hp
    obtain ⟨w,hw⟩ := native_pgw_pos_kernel_fibre _ _ _ hp
    by_cases hF : nativeCyclicCanonicalForestLegal r W T (nativeCyclicCanonicalSeedList u).sum w
    · rw [ite_eq_left hF] at hw
      obtain ⟨canvas,hc,hp'⟩ := native_pgw_pos_map_fibre _ _ _ hw
      unfold forestPlantedCoreCanvasRelabel at hp'
      obtain ⟨σ,hσ,_⟩ := native_pgw_pos_map_fibre _ _ _ hp'
      rw [←hσ] at hc
      intro i
      cases hUi : u i with
      | none => exact (hL.1 i hUi).elim
      | some j => exact ⟨j,rfl,by simpa [hUi] using native_pgw_canvas_profile u w hF σ C hc i⟩
    · rw [ite_eq_right hF] at hw
      simp [dummy] at hw
  · rw [ite_eq_right hL] at hp
    simp [dummy] at hp

#print axioms native_pgw_kernel_recovers_profile
end
end JSP960.CriticalQuery.FixedSample
