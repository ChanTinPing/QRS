module

public import CriticalQueryTrueResidualForestNativeCoreShortCatalog
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestHoleMap (H : Finset V) : H ↪ V :=
  ⟨Subtype.val,Subtype.val_injective⟩

omit [Fintype V] in
theorem forest_chordless_support_hole_iff (G : SimpleGraph V) (H : Finset V) (F : Finset H) :
    forestChordlessCycleSupport (G.comap (Subtype.val : H→V)) F ↔
      forestChordlessCycleSupport G (F.map (forestHoleMap H)) := by
  classical
  have forward (m : ℕ) (e : Fin (m+1) ↪ H) :
      univ.image (e.trans (forestHoleMap H)) = (univ.image e).map (forestHoleMap H) := by
    rw [←map_eq_image (f:=e.trans (forestHoleMap H)),←map_eq_image (f:=e),map_map]
  constructor
  · rintro ⟨m,hm,e,hA,hC,he⟩
    exact ⟨m,hm,e.trans (forestHoleMap H),hA,hC,(forward m e).trans (congrArg _ he)⟩
  · rintro ⟨m,hm,e,hA,hC,he⟩
    have heH (i : Fin (m+1)) : e i∈H := by
      have hi : e i∈F.map (forestHoleMap H) := he ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
      obtain ⟨x,hx,hx'⟩ := mem_map.mp hi
      exact hx' ▸ x.property
    let e' : Fin (m+1) ↪ H := ⟨fun i=>⟨e i,heH i⟩,fun i j h=>e.injective (congrArg Subtype.val h)⟩
    have he' : e'.trans (forestHoleMap H) = e := rfl
    have hMap := forward m e'
    rw [he',he] at hMap
    refine ⟨m,hm,e',hA,hC,?_⟩
    exact map_injective (forestHoleMap H) hMap.symm

theorem forest_core_catalog_hole_map (G : SimpleGraph V) (H : Finset V) (K : Finset ℕ) :
    (forestCoreCatalogLengths (G.comap (Subtype.val : H→V)) K).map
      (⟨fun F=>F.map (forestHoleMap H),map_injective (forestHoleMap H)⟩ : Finset H ↪ Finset V) =
    (forestCoreCatalogLengths G K).filter (fun F=>F⊆H) := by
  classical
  ext F
  simp only [mem_map,forestCoreCatalogLengths,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨U,⟨hK,hC⟩,rfl⟩
    refine ⟨⟨by simpa using hK,(forest_chordless_support_hole_iff G H U).mp hC⟩,?_⟩
    intro v hv
    obtain ⟨u,_,rfl⟩ := mem_map.mp hv
    exact u.property
  · rintro ⟨⟨hK,hC⟩,hsub⟩
    let U := H.attach.filter fun u=>u.val∈F
    have hU : U.map (forestHoleMap H)=F := by
      ext v
      simp only [U,mem_map,mem_filter,mem_attach,true_and]
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact hu
      · intro hv
        exact ⟨⟨v,hsub hv⟩,hv,rfl⟩
    have hC' := (forest_chordless_support_hole_iff G H U).mpr (hU.symm ▸ hC)
    have hK' : U.card∈K := by rw [←card_map (f:=forestHoleMap H),hU]; exact hK
    exact ⟨U,⟨hK',hC'⟩,hU⟩

theorem forest_core_hole_weight_exact (G : SimpleGraph V) (H : Finset V) (K : Finset ℕ)
    (q : ℝ) :
    (∑ F∈forestCoreCatalogLengths (G.comap (Subtype.val : H→V)) K,q^F.card) =
    ∑ F∈(forestCoreCatalogLengths G K).filter (fun F=>F⊆H),q^F.card := by
  rw [←forest_core_catalog_hole_map]
  simp only [sum_map,Function.Embedding.coeFn_mk,card_map]

theorem forest_core_quotient_omit_intensity (G : SimpleGraph V) (K : Finset ℕ) (M : ℕ)
    (hK : ∀j∈K,3≤j∧j≤M) (Z : Finset V) (q lam nu B : ℝ) (φ : V→ℝ)
    (hq : 0≤q) (hl : 0<lam) (hν : nu=q*lam) (hν₁ : nu<1) (hB : 0≤B) (hφ : ∀x,φ x≠0)
    (hRet : ∀ x j,3≤j → forestKernelIterate univ (forestPerronTransition (forestAdjMatrix G) lam φ)
      (forestPointAtom x) j x≤B) :
    let H := (univ : Finset V)\Z
    (∑ F∈forestCoreCatalogLengths G K,q^F.card) -
      (∑ F∈forestCoreCatalogLengths (G.comap (Subtype.val : H→V)) K,q^F.card) ≤
        (Z.card:ℝ)*B/(1-nu) := by
  dsimp only
  rw [forest_core_hole_weight_exact]
  have he (F : Finset V) : F⊆univ\Z ↔ Disjoint F Z := by
    simp only [subset_iff,mem_sdiff,mem_univ,true_and,disjoint_left]
  simp_rw [he]
  exact forest_actual_core_removed_intensity G K M hK Z q lam nu B φ hq hl hν hν₁ hB hφ hRet

#print axioms forest_core_catalog_hole_map
#print axioms forest_core_quotient_omit_intensity
end
end JSP960.CriticalQuery.FixedSample
