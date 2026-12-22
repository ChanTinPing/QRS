module

public import CriticalQueryActualLateNativeCyclicPGWAssemblyAtom
public import CriticalQueryActualLateNativeReferenceForestAtomPGWLegalKey
public import CriticalQueryActualLateNativeCyclicPGWChartParent
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section

theorem native_pgw_canvas_to_prefix_injection
    (r W T : ℕ) (ls : List ℕ) (w : Path (Option (Fin (W+3))) T)
    (hr : (forestPlantedOrdinalFromTape ls.sum W T w).known≤r)
    [Fintype (Fin (forestPlantedOrdinalFromTape ls.sum W T w).known↪Fin r)]
    [Nonempty (Fin (forestPlantedOrdinalFromTape ls.sum W T w).known↪Fin r)] :
    let D := forestPlantedOrdinalFromTape ls.sum W T w
    let E := forestPlantedDecoratedOrdinalPairs (nativeCyclicCanonicalSeedPairs 0 ls) D
    mapLaw (forestPlantedCoreCanvasRelabel (forestPlantedCoreCanvas r W T
      (nativeCyclicCanonicalSeedPairs 0 ls) ls.sum w)) nativeCyclicCanvasOptionKey =
      mapLaw (uniformFinite (Fin D.known↪Fin r))
        (fun e=>some (nativeCycleKeyFromPairs r (forestPlaceOrdinalPairs E e))) := by
  intro D E
  have hc : forestPlantedCoreCanvas r W T (nativeCyclicCanonicalSeedPairs 0 ls) ls.sum w =
      nativeCanvasLift hr E := by
    unfold forestPlantedCoreCanvas
    change (if hh : D.known≤r then nativeCanvasLift hh E else none)=_
    rw [dite_eq_left hr]
  rw [hc]
  unfold forestPlantedCoreCanvasRelabel
  rw [map_comp_law]
  let c := Fin.castLEEmb hr
  have hEq (σ : Equiv.Perm (Fin r)) :
      nativeCyclicCanvasOptionKey (forestPlantedCoreCanvasPerm (nativeCanvasLift hr E) σ)=
        some (nativeCycleKeyFromPairs r (forestPlaceOrdinalPairs E (c.trans σ.toEmbedding))) := by
    change some (nativeCycleKeyFromPairs r ((E.image (Prod.map (Fin.castLE hr) (Fin.castLE hr))).image
        (Prod.map σ σ)))=some (nativeCycleKeyFromPairs r (forestPlaceOrdinalPairs E (c.trans σ.toEmbedding)))
    rw [image_image]
    rfl
  have hFun : (nativeCyclicCanvasOptionKey ∘ forestPlantedCoreCanvasPerm (nativeCanvasLift hr E)) =
      (fun e=>some (nativeCycleKeyFromPairs r (forestPlaceOrdinalPairs E e))) ∘
        (fun σ : Equiv.Perm (Fin r)=>c.trans σ.toEmbedding) := funext hEq
  rw [hFun,←map_comp_law,forest_uniform_perm_subplacement c]

theorem native_pgw_prefix_injection_chart {r k : ℕ}
    (ls : List ℕ) (D : ForestPlantedOrdinalFrame) (hk : D.known=k)
    (hR : k≤r) (hLengths : ∀ l∈ls,4≤l)
    (hD : ForestPlantedOrdinalParentGood ls.sum D) (hU : NativePGWUniqueParents ls.sum D)
    (e : Fin k↪Fin r) :
    let E := forestPlantedDecoratedOrdinalPairs (nativeCyclicCanonicalSeedPairs 0 ls) D
    let f := ((finCongr hk).toEmbedding).trans e
    ∃ F : NativePgwGraphChart (nativeGraphOfPairs (forestPlaceOrdinalPairs E f)),
      F.ls=ls ∧ F.D=D ∧ ∀ i : Fin k,F.σ (Fin.castLE hR i)=e i := by
  intro E f
  obtain ⟨σ,hσ⟩ := forest_fin_embeddings_are_permutation_equivalent (Fin.castLEEmb hR) e
  have hσ' : ∀ i : Fin k,σ (Fin.castLE hR i)=e i := hσ
  let U := nativePGWDecoratedNatPairs ls D
  have hp := native_pgw_lift_decoration_exact r ls D (hk.symm ▸ hR) hD
  have hWell := native_pgw_decorated_wellformed ls D
    (fun l h=>(show 3≤4 by decide).trans (hLengths l h)) hD
  have hRelabel :
      forestPlaceOrdinalPairs E f=(finiteOrdinalPairs r U).image (Prod.map σ σ) := by
    rw [←hp,forestPlaceOrdinalPairs,image_image]
    apply image_congr
    intro uv _
    apply Prod.ext
    · exact (hσ' ((finCongr hk) uv.1)).symm
    · exact (hσ' ((finCongr hk) uv.2)).symm
  refine ⟨⟨ls,D,hD,hU,by omega,hLengths,σ,?_⟩,rfl,rfl,hσ'⟩
  intro i j
  rw [hRelabel]
  exact ((nativeGraphOfPairsRelabel (finiteOrdinalPairs r U) σ).map_rel_iff).trans
    (native_pgw_typed_pairs_graph_adj U hWell i j)

#print axioms native_pgw_canvas_to_prefix_injection
#print axioms native_pgw_prefix_injection_chart
end
end JSP960.CriticalQuery.FixedSample

