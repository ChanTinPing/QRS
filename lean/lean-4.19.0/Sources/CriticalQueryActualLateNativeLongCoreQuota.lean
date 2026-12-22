module

public import CriticalQueryActualLateNativeLongCoreRead
public import CriticalQueryTrueResidualForestNativeCoreJanossyVeto
public import CriticalQueryActualLateNativeHoleUniformInjection
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem native_long_core_hole_readout (G : SimpleGraph V) (U : Finset V)
    (M : ℕ) (D : Finset ↥U) :
    nativeLongCoreEvent (G.comap (Subtype.val : ↥U→V)) M D ↔
      nativeLongCoreEvent G M (D.map (forestHoleMap U)) := by
  classical
  constructor
  · rintro ⟨C,hC,hM,hSub⟩
    refine ⟨C.map (forestHoleMap U),(forest_chordless_support_hole_iff G U C).mp hC,?_,?_⟩
    · rwa [card_map]
    · exact map_subset_map.mpr hSub
  · rintro ⟨C,hC,hM,hSub⟩
    let T := D.filter (fun a=>a.val∈C)
    have hT : T.map (forestHoleMap U)=C := by
      ext x
      constructor
      · intro h
        obtain ⟨y,hy,rfl⟩ := mem_map.mp h
        exact (mem_filter.mp hy).2
      · intro hx
        obtain ⟨y,hy,rfl⟩ := mem_map.mp (hSub hx)
        exact mem_map.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
    refine ⟨T,(forest_chordless_support_hole_iff G U T).mpr (hT.symm ▸ hC),?_,filter_subset _ _⟩
    rw [←card_map (f:=forestHoleMap U),hT]
    exact hM

set_option maxHeartbeats 2600000 in
theorem native_fine_acyclic_failure_le_long_core_trace
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r M : ℕ) (hr : r≤U.card) (hr0 : 0<r)
    [Fintype (Fin r↪↥U)] [Nonempty (Fin r↪↥U)]
    (C ν : ℝ) (hC : 0≤C) (hν : 0≤ν) (hν1 : ν<1)
    (hTr : ∀ l>M,((r:ℝ)/U.card)^l*
        forestWalkTrace univ (forestAdjMatrix (G.comap (Subtype.val : ↥U→V))) l≤C*ν^l) :
    let K := (range (M+1)).filter (fun l=>3≤l)
    pathMean (uniformFinite (Fin r↪↥U)) (fun e=>
      if (nativeCyclicFineInjectionKey G U r K e).2.2≠true then (1:ℝ) else 0)≤
      C*ν^(M+1)/(1-ν) := by
  classical
  intro K
  let u := fun D : Finset V=>if nativeLongCoreEvent G M D then (1:ℝ) else 0
  have h :
      pathMean (uniformFinite (Fin r↪↥U)) (fun e=>
        if (nativeCyclicFineInjectionKey G U r K e).2.2≠true then (1:ℝ) else 0)≤
      pathMean (uniformFinite (Fin r↪↥U)) (fun e=>u ((univ : Finset (Fin r)).image (Subtype.val ∘ e))) := by
    unfold pathMean
    apply sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left _ ((uniformFinite (Fin r↪↥U)).nonneg e)
    dsimp only
    have hMap : (univ.image e).map (forestHoleMap U)=(univ : Finset (Fin r)).image (Subtype.val ∘ e) := by
      rw [map_eq_image,image_image]
      rfl
    by_cases hh : (nativeCyclicFineInjectionKey G U r K e).2.2≠true
    · have h' := (native_long_core_hole_readout G U M (univ.image e)).mp
        (native_nonforest_fine_entails_long_core G U r M e hh)
      unfold u
      rw [hMap] at h'
      rw [ite_eq_left hh,ite_eq_left h']
    · simp only [ite_eq_right hh]
      unfold u
      split <;> norm_num
  refine h.trans ?_
  rw [forest_injection_image_mean U r hr u,←forest_slice_mean_hole_map]
  have he : (fun D : Finset ↥U=>u (D.map (forestHoleMap U)))=
      (fun D : Finset ↥U=>if nativeLongCoreEvent (G.comap (Subtype.val : ↥U→V)) M D then (1:ℝ) else 0) := by
    funext D
    have h := native_long_core_hole_readout G U M D
    by_cases hh : nativeLongCoreEvent (G.comap (Subtype.val : ↥U→V)) M D
    · unfold u
      rw [ite_eq_left hh,ite_eq_left (h.mp hh)]
    · unfold u
      rw [ite_eq_right hh,ite_eq_right (fun h'=>hh (h.mpr h'))]
  rw [he]
  exact native_slice_core_long_trace_budget _ M r (by simpa using hr) hr0 C ν hC hν hν1
    (fun l hl=>by simpa only [Fintype.card_coe] using hTr l hl)

#print axioms native_fine_acyclic_failure_le_long_core_trace
end
end JSP960.CriticalQuery.FixedSample

