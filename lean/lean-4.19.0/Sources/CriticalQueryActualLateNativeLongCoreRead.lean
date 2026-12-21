module

public import CriticalQueryActualLateNativeLongCoreBudget
public import CriticalQueryActualLateNativeCyclicFrozenKey
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section

theorem native_chordless_support_embedding_map {A B : Type*} [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph B) (e : A↪B) (D : Finset A)
    (h : forestChordlessCycleSupport (G.comap e) D) :
    forestChordlessCycleSupport G (D.map e) := by
  classical
  obtain ⟨m,hm,b,hA,hC,he⟩ := h
  refine ⟨m,hm,b.trans e,hA,hC,?_⟩
  rw [←he,←map_eq_image,←map_eq_image,Finset.map_map]

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 2200000 in
omit [Fintype V] in
theorem native_nonforest_fine_entails_long_core
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r M : ℕ) (e : Fin r↪↥U)
    (h : (nativeCyclicFineInjectionKey G U r ((range (M+1)).filter (fun l=>3≤l)) e).2.2≠true) :
    nativeLongCoreEvent (G.comap (Subtype.val : ↥U→V)) M (univ.image e) := by
  classical
  let K := (range (M+1)).filter (fun l=>3≤l)
  let E := nativeInjectionPairs G U r e
  let C := nativeLabelledCycleKey r K E
  let F := nativeForestPositions r C
  let f : F↪↥U := ⟨fun x=>e x.val,fun x y h=>Subtype.ext (e.injective h)⟩
  let G₀ := G.comap (Subtype.val : ↥U→V)
  have hc : ¬(G₀.comap f).IsAcyclic := by
    change decide (G₀.comap f).IsAcyclic≠true at h
    exact fun hh=>h (decide_eq_true hh)
  obtain ⟨D,hD⟩ := native_nonforest_has_chordless_support _ hc
  let D₀ := D.map f
  have hA : forestChordlessCycleSupport G₀ D₀ :=
    native_chordless_support_embedding_map G₀ f D hD
  let a : F↪Fin r := ⟨Subtype.val,Subtype.val_injective⟩
  let D₁ := D.map a
  have hA' : forestChordlessCycleSupport (nativeGraphOfPairs E) D₁ := by
    apply native_chordless_support_embedding_map (nativeGraphOfPairs E) a D
    rw [native_graph_injection_read G U r e]
    exact hD
  have hD₁ : D₁⊆univ\C.1 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,y.property⟩
  have hCard : 3≤D.card := by
    obtain ⟨m,hm,x,hZ,hC,hEq⟩ := hD
    rw [←hEq,card_image_of_injective _ x.injective,card_univ,Fintype.card_fin]
    exact hm
  have hNo : D₁∉forestCoreCatalogLengths (nativeGraphOfPairs E) K := by
    intro hr
    obtain ⟨m,hm,x,hZ,hC,hE⟩ := hA'
    have hx : x 0∈D₁ := hE ▸ mem_image.mpr ⟨0,mem_univ _,rfl⟩
    have hR : x 0∈C.1 := mem_filter.mpr ⟨mem_univ _,⟨D₁,hr,x 0,hx,Reachable.rfl⟩⟩
    exact (mem_sdiff.mp (hD₁ hx)).2 hR
  have hLong : M<D.card := by
    by_contra hn
    apply hNo
    have hk : D.card∈K := mem_filter.mpr ⟨mem_range.mpr (by omega),hCard⟩
    exact mem_filter.mpr ⟨mem_univ _,by unfold D₁; rw [card_map]; exact ⟨hk,hA'⟩⟩
  refine ⟨D₀,hA,by simpa only [D₀,card_map] using hLong,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  exact mem_image_of_mem e (mem_univ y.val)

#print axioms native_nonforest_fine_entails_long_core
end
end JSP960.CriticalQuery.FixedSample

