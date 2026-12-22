module

public import CriticalQueryActualLateNativeCyclicPGWReferenceComplete
public import CriticalQueryActualLateNativeLongCoreProduction
public import CriticalQueryActualLateReferencePhysicalEdgediff
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Filter
open scoped Classical Topology
noncomputable section

theorem native_no_short_chordless_ring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hTF : NoTriangle G) (C : Finset V)
    (hC : forestChordlessCycleSupport G C) : 4≤C.card := by
  obtain ⟨m,hm,e,hAdj,_,hEq⟩ := hC
  have he : C.card=m+1 := by
    rw [←hEq,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]
  by_contra! h
  have hM : m=2 := by omega
  subst m
  have h01 : G.Adj (e 0) (e 1) := hAdj 0
  have h12 : G.Adj (e 1) (e 2) := hAdj 1
  have h20 : G.Adj (e 2) (e 0) := hAdj 2
  exact hTF _ _ _ h01 (G.symm.symm _ _ h20) h12

theorem native_cyclic_catalogue_remove_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hTF : NoTriangle G) (M : ℕ) :
    forestCoreCatalogLengths G ((range (M+1)).filter (fun l=>3≤l))=
      forestCoreCatalogLengths G (nativePGWCatalog (M-3)) := by
  ext C
  simp only [forestCoreCatalogLengths,mem_filter,mem_univ,true_and,nativePGWCatalog,mem_image,mem_range]
  constructor
  · rintro ⟨⟨hM,_⟩,hc⟩
    have hL := native_no_short_chordless_ring G hTF C hc
    exact ⟨⟨C.card-4,by omega,by omega⟩,hc⟩
  · rintro ⟨⟨j,hj,hCE⟩,hc⟩
    exact ⟨⟨by omega,by omega⟩,hc⟩

theorem native_labelled_cyclic_catalogue_remove_three
    (r M : ℕ) (E : Finset (Fin r×Fin r)) (hTF : NoTriangle (nativeGraphOfPairs E)) :
    nativeLabelledCycleKey r ((range (M+1)).filter (fun l=>3≤l)) E=
      nativeLabelledCycleKey r (nativePGWCatalog (M-3)) E := by
  unfold nativeLabelledCycleKey nativeReachFromCatalog
  rw [native_cyclic_catalogue_remove_three _ hTF]

theorem native_reference_cyclic_catalogue_remove_three
    (r M : ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1) :
    nativeReferenceCycleKeyLaw r ((range (M+1)).filter (fun l=>3≤l)) q hq h1=
      nativeReferenceCycleKeyLaw r (nativePGWCatalog (M-3)) q hq h1 := by
  let P := criticalReferenceTFLaw (univ : Finset (Fin r)) q hq h1
  let read := nativeReferenceCycleBitsRead r
  unfold nativeReferenceCycleKeyLaw
  have hlaw : nativeERResidualLabelledLaw r q hq h1=mapLaw P read :=
    native_er_uniform_relabel_is_same_TF_law r q hq h1
  rw [hlaw,mapLaw_composite,mapLaw_composite]
  apply eqLaw_of_mass
  funext C
  rw [forest_planted_map_mass_event,forest_planted_map_mass_event]
  rw [native_reference_TF_event_ratio,native_reference_TF_event_ratio]
  have hEv : (fun w=>erTriangleFree (univ : Finset (Fin r)) w ∧
      (nativeLabelledCycleKey r ((range (M+1)).filter (fun l=>3≤l)) ∘ read) w=C)=
    (fun w=>erTriangleFree (univ : Finset (Fin r)) w ∧
      (nativeLabelledCycleKey r (nativePGWCatalog (M-3)) ∘ read) w=C) := by
    funext w
    apply propext
    by_cases hTF : erTriangleFree (univ : Finset (Fin r)) w
    · have hG : NoTriangle (nativeGraphOfPairs (read w)) := by
        change NoTriangle (nativeGraphOfPairs (nativeReferenceCycleBitsRead r w))
        rw [native_reference_cycle_pair_graph]
        exact reference_roster_graph_no_triangle univ w hTF
      have hEq := native_labelled_cyclic_catalogue_remove_three r M (read w) hG
      simp only [Function.comp_apply,hTF,true_and]
      rw [hEq]
    · simp [hTF]

  simp only [Function.comp_apply] at hEv
  rw [hEv]

#print axioms native_reference_cyclic_catalogue_remove_three
end
end JSP960.CriticalQuery.FixedSample
