module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWCanvasGood
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable SimpleGraph
open scoped Classical
noncomputable section

def nativePGWCatalog (L : ℕ) := (range L).image (fun j=>j+4)

theorem native_pgw_seed_lengths_exact {r L : ℕ} (u : Fin L→Option (Fin r)) :
    ∀ l∈nativeCyclicCanonicalSeedList u,4≤l ∧ l∈nativePGWCatalog L := by
  intro l h
  unfold nativeCyclicCanonicalSeedList at h
  obtain ⟨v,hv,hl⟩ := List.mem_flatten.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  have hEq : l=i.val+4 := (List.mem_replicate.mp hl).2
  exact ⟨by omega,mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,hEq.symm⟩⟩

theorem native_pgw_typed_good_relabel (r : ℕ) (K : Finset ℕ) (E : Finset (Fin r×Fin r))
    (σ : Equiv.Perm (Fin r)) (h : NativePGWGoodKey K (nativeCycleKeyFromPairs r E)) :
    NativePGWGoodKey K (nativeCycleKeyFromPairs r (E.image (Prod.map σ σ))) ∧
      (nativeCycleKeyFromPairs r (E.image (Prod.map σ σ))).1.card=(nativeCycleKeyFromPairs r E).1.card := by
  let F := E.image (Prod.map σ σ)
  let e := nativeGraphOfPairsRelabel E σ
  have hF : nativePairsWellFormed F := native_pairs_well_formed_relabel E σ h.1
  have hFresh : NoTriangle (nativeGraphOfPairs F) := by
    intro x y z ha hb hc
    exact h.2.1 (e.symm x) (e.symm y) (e.symm z)
      ((e.symm.map_rel_iff).mpr ha) ((e.symm.map_rel_iff).mpr hb) ((e.symm.map_rel_iff).mpr hc)
  have hEdge : (nativeLabelledCycleKey r K F).2=F := by
    unfold F
    have hPre : nativeLabelledCycleKey r K E=nativeCycleKeyFromPairs r E := h.2.2.1
    rw [native_cycle_key_edges_relabel,hPre]
    rfl
  have hKey : nativeLabelledCycleKey r K F=nativeCycleKeyFromPairs r F := by
    have hh := native_cycle_key_vertices_exact r K F
    rw [hEdge] at hh
    exact hh.symm
  have hSupp : (nativeCycleKeyFromPairs r F).1=((nativeCycleKeyFromPairs r E).1).image σ := by
    unfold nativeCycleKeyFromPairs F
    rw [image_image,image_image]
    rfl
  have hN : (nativeCycleKeyFromPairs r F).1.card=(nativeCycleKeyFromPairs r E).1.card := by
    rw [hSupp,card_image_of_injective _ σ.injective]
  refine ⟨⟨hF,hFresh,hKey,?_⟩,hN⟩
  have hInj : Function.Injective (Prod.map σ σ) := by
    intro x y he
    exact Prod.ext (σ.injective (congrArg Prod.fst he)) (σ.injective (congrArg Prod.snd he))
  change F.card=2*(nativeCycleKeyFromPairs r F).1.card
  rw [hN]
  unfold F
  rw [card_image_of_injective _ hInj]
  exact h.2.2.2

theorem native_pgw_canonical_legal_canvas_key {r W T L : ℕ}
    (u : Fin L→Option (Fin r)) (w : Path (Option (Fin (W+3))) T)
    (h : nativeCyclicCanonicalForestLegal r W T (nativeCyclicCanonicalSeedList u).sum w)
    (σ : Equiv.Perm (Fin r)) :
    let x := forestPlantedCoreCanvasPerm (forestPlantedCoreCanvas r W T
      (nativeCyclicCanonicalSeedPairs 0 (nativeCyclicCanonicalSeedList u)) (nativeCyclicCanonicalSeedList u).sum w) σ
    ∃ C,nativeCyclicCanvasOptionKey x=some C ∧
      NativePGWGoodKey (nativePGWCatalog L) C ∧ C.1.card≤T := by
  intro x
  let ls := nativeCyclicCanonicalSeedList u
  let D := forestPlantedOrdinalFromTape ls.sum W T w
  have hR : D.known≤r := h.2.2.1
  have hT : D.known≤T := h.2.2.2
  obtain ⟨hP,hU⟩ := native_pgw_clean_frame_parent ls.sum W T w h.1
  have hRaw := native_pgw_finite_key_good r (nativePGWCatalog L) ls D hR
    (native_pgw_seed_lengths_exact u) hP hU
  let E := finiteOrdinalPairs r (nativePGWDecoratedNatPairs ls D)
  let F := E.image (Prod.map σ σ)
  have hEq : nativeCyclicCanvasOptionKey x=some (nativeCycleKeyFromPairs r F) := by
    change nativeCyclicCanvasOptionKey (forestPlantedCoreCanvasPerm
      (if hr : D.known≤r then nativeCanvasLift hr (forestPlantedDecoratedOrdinalPairs
        (nativeCyclicCanonicalSeedPairs 0 ls) D) else none) σ)=_
    rw [dite_eq_left hR]
    unfold nativeCanvasLift forestPlantedCoreCanvasPerm nativeCyclicCanvasOptionKey
    rw [native_pgw_lift_decoration_exact r ls D hR hP]
    rfl
  obtain ⟨hGood,hSize⟩ := native_pgw_typed_good_relabel r (nativePGWCatalog L) E σ hRaw.1
  refine ⟨nativeCycleKeyFromPairs r F,hEq,hGood,?_⟩
  rw [hSize,hRaw.2]
  exact hT

#print axioms native_pgw_canonical_legal_canvas_key
end
end JSP960.CriticalQuery.FixedSample
