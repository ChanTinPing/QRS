module

public import CriticalQueryActualLateNativeCyclicDebt
public import CriticalQueryTrueResidualForestNativeCorePlantedReach
public import CriticalQueryTrueResidualForestNativeCoreHoleMap
@[expose] public section

/-! Exact identity of the natural labelled cyclic key under the
physical sample-label bijection. No limit theorem is used. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

theorem forest_chordless_support_iso_map (G : SimpleGraph I) (H : SimpleGraph J)
    (e : G≃g H) (D : Finset I) :
    forestChordlessCycleSupport G D→forestChordlessCycleSupport H (D.map e.toEquiv.toEmbedding) := by
  intro h
  obtain ⟨m,hm,b,hAdj,hCh,he⟩ := h
  let c := b.trans e.toEquiv.toEmbedding
  refine ⟨m,hm,c,?_,?_,?_⟩
  · intro i
    exact e.map_rel_iff.mpr (hAdj i)
  · intro i j hA
    exact hCh i j (e.map_rel_iff.mp hA)
  · rw [←he,←map_eq_image,←map_eq_image,Finset.map_map]

omit [DecidableEq I] [DecidableEq J] in
private theorem native_iso_finset_map_symm (G : SimpleGraph I) (H : SimpleGraph J)
    (e : G≃g H) (D : Finset I) :
    (D.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding=D := by
  ext x
  simp only [mem_map]
  constructor
  · rintro ⟨y,⟨u,hu,hu'⟩,hy⟩
    have h1 : e u=y := hu'
    have h2 : e.symm y=x := hy
    rw [←h1] at h2
    have h3 : u=x := by simpa using h2
    exact h3 ▸ hu
  · intro hx
    exact ⟨e x,⟨x,hx,rfl⟩,e.symm_apply_apply x⟩

theorem forest_chordless_catalog_iso_iff [Fintype I] [Fintype J]
    (G : SimpleGraph I) (H : SimpleGraph J) (e : G≃g H) (K : Finset ℕ) (D : Finset I) :
    D∈forestCoreCatalogLengths G K ↔
       D.map e.toEquiv.toEmbedding∈forestCoreCatalogLengths H K := by
  constructor
  · intro hD
    have h := (mem_filter.mp hD).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [card_map]; exact ⟨h.1,forest_chordless_support_iso_map G H e D h.2⟩⟩
  · intro hD
    have hd := (mem_filter.mp hD).2
    rw [card_map] at hd
    have hh := forest_chordless_support_iso_map H G e.symm _ hd.2
    have hInv := native_iso_finset_map_symm G H e D
    rw [hInv] at hh
    exact mem_filter.mpr ⟨mem_univ _,hd.1,hh⟩

theorem forest_catalog_reach_iso [Fintype I] [Fintype J]
    (G : SimpleGraph I) (H : SimpleGraph J) (e : G≃g H) (K : Finset ℕ) (x : I) :
    (∃ C∈forestCoreCatalogLengths G K,∃ y∈C,G.Reachable y x) ↔
    (∃ F∈forestCoreCatalogLengths H K,∃ z∈F,H.Reachable z (e x)) := by
  constructor
  · rintro ⟨D,hD,y,hy,hr⟩
    exact ⟨D.map e.toEquiv.toEmbedding,(forest_chordless_catalog_iso_iff G H e K D).mp hD,
      e y,mem_map_of_mem _ hy,hr.map e.toHom⟩
  · rintro ⟨F,hF,z,hz,hr⟩
    let D := F.map e.symm.toEquiv.toEmbedding
    have he : D.map e.toEquiv.toEmbedding=F := native_iso_finset_map_symm H G e.symm F
    have h : D∈forestCoreCatalogLengths G K :=
      (forest_chordless_catalog_iso_iff G H e K D).mpr (he.symm ▸ hF)
    refine ⟨D,h,e.symm z,mem_map_of_mem _ hz,?_⟩
    simpa using hr.map e.symm.toHom

variable {V : Type*} [Fintype V] [DecidableEq V]

def forestPhysicalCorePacket (G : SimpleGraph V) (K : Finset ℕ) (S : Finset V) :
    Finset (Finset V) :=
  (forestCoreCatalogLengths G K).filter (fun D=>D⊆S)

def forestPhysicalCoreSeed (G : SimpleGraph V) (K : Finset ℕ) (S : Finset V) : Finset V :=
  (forestPhysicalCorePacket G K S).biUnion id

theorem forest_physical_core_seed_subset (G : SimpleGraph V) (K : Finset ℕ) (S : Finset V) :
    forestPhysicalCoreSeed G K S⊆S := by
  intro x hx
  obtain ⟨C,hC,hx⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp hC).2 hx

theorem native_catalog_reach_on_sample
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (d : V) (k : ℕ) (hS : S.card=k)
    (K : Finset ℕ) (x : Fin k) :
    x∈nativeReachFromCatalog k K (nativeOrdinalSamplePairs G k d S) ↔
      forestSeedReachable G S (forestPhysicalCoreSeed G K S) (nativeSampleEquiv S d k hS x).val := by
  let e := nativeOrdinalSampleGraphIso G S d k hS
  have hx : (e x).val=(nativeSampleEquiv S d k hS x).val := rfl
  rw [←hx]
  unfold nativeReachFromCatalog
  rw [mem_filter,and_iff_right (mem_univ x)]
  refine (forest_catalog_reach_iso _ _ e K x).trans ?_
  constructor
  · rintro ⟨D,hD,y,hy,hr⟩
    refine ⟨y,e x,?_,rfl,hr⟩
    refine mem_biUnion.mpr ⟨D.map (forestHoleMap S),?_,mem_map_of_mem _ hy⟩
    unfold forestPhysicalCorePacket
    rw [←forest_core_catalog_hole_map]
    exact mem_map.mpr ⟨D,hD,rfl⟩
  · rintro ⟨y,z,hy,hz,hr⟩
    have hz' : z=e x := Subtype.ext hz
    rw [hz'] at hr
    obtain ⟨D,hD,hy⟩ := mem_biUnion.mp hy
    have hd : D∈(forestCoreCatalogLengths G K).filter (fun D=>D⊆S) := hD
    rw [←forest_core_catalog_hole_map] at hd
    obtain ⟨F,hF,rfl⟩ := mem_map.mp hd
    obtain ⟨u,hu,huy⟩ := mem_map.mp hy
    have hEq : u=y := Subtype.ext huy
    exact ⟨F,hF,y,hEq ▸ hu,hr⟩

#print axioms forest_catalog_reach_iso
#print axioms native_catalog_reach_on_sample
end
end JSP960.CriticalQuery.FixedSample

