module

public import CriticalQueryActualLateNativeCyclicPGWChartSeedWord
public import CriticalQueryActualLateNativeReferenceForestAtomPGWCountProfile
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section

set_option maxHeartbeats 4600000 in
theorem native_pgw_chart_catalogue_images {r : ℕ} {G : SimpleGraph (Fin r)}
    (F : NativePgwGraphChart G) (K : Finset ℕ) (hLens : ∀ l∈F.ls,l∈K) :
    forestCoreCatalogLengths G K=(nativePGWSeedSupports r 0 F.ls).image
      (fun B=>B.map F.σ.toEmbedding) := by
  let U := nativePGWDecoratedNatPairs F.ls F.D
  let G₀ := nativeGraphOfPairs (finiteOrdinalPairs r U)
  have hW := native_pgw_decorated_wellformed F.ls F.D
    (fun l h=>(by decide : 3≤4).trans (F.hLengths l h)) F.hD
  let e : G₀≃g G := ⟨F.σ,fun {a b}=> (F.hAdj a b).trans (native_pgw_typed_pairs_graph_adj U hW a b).symm⟩
  have hC : forestCoreCatalogLengths G₀ K=nativePGWSeedSupports r 0 F.ls :=
    native_pgw_exact_catalog_supports r K F.ls F.D F.hR (fun l h=>⟨F.hLengths l h,hLens l h⟩) F.hD F.hU
  ext B
  simp only [mem_image]
  constructor
  · intro h
    let A := B.map F.σ.symm.toEmbedding
    have hB : A.map F.σ.toEmbedding=B := by
      unfold A
      rw [Finset.map_map]
      simp
    have hE : A.map e.toEquiv.toEmbedding=B := hB
    have ha := (forest_chordless_catalog_iso_iff G₀ G e K A).2 (hE ▸ h)
    rw [hC] at ha
    exact ⟨A,ha,hB⟩
  · rintro ⟨A,hA,rfl⟩
    apply (forest_chordless_catalog_iso_iff G₀ G e K A).1
    rwa [hC]

theorem native_pgw_interval_start_unique (r a b j : ℕ) (hj : 0<j) (ha : a+j≤r) (hb : b+j≤r)
    (h : nativePGWInterval r a j=nativePGWInterval r b j) : a=b := by
  let x : Fin r := ⟨a,by omega⟩
  let y : Fin r := ⟨b,by omega⟩
  have hx : x∈nativePGWInterval r a j := mem_filter.mpr ⟨mem_univ _,le_rfl,by
    change a<a+j
    omega⟩
  have hy : y∈nativePGWInterval r b j := mem_filter.mpr ⟨mem_univ _,le_rfl,by
    change b<b+j
    omega⟩
  have hba := (mem_filter.mp (h ▸ hx)).2.1
  have hab := (mem_filter.mp (h.symm ▸ hy)).2.1
  exact le_antisymm hab hba

theorem native_pgw_interval_fits_of_entered {r : ℕ} {G : SimpleGraph (Fin r)}
    (F : NativePgwGraphChart G) (A : Finset (Fin r))
    (hA : A∈nativePGWSeedSupports r 0 F.ls)
    (j : ℕ) (hJ : A.card=j) (a : ℕ) (h : A=nativePGWInterval r a j) : a+j≤r := by
  have hCard : (nativePGWInterval r a j).card=j := h.symm ▸ hJ
  have hL : (nativePGWInterval r a j).card≤r-a := by
    have hsub : nativePGWInterval r a j⊆(univ : Finset (Fin r)).filter (fun x=>a≤x.val) :=
      fun x hx=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩
    have hSet : ((univ : Finset (Fin r)).filter fun x=>a≤x.val).card=r-a := by
      let e : Fin (r-a)↪Fin r:=⟨fun i=>⟨a+i.val,by have := i.isLt;omega⟩,
        fun i k h=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
      have hh : ((univ : Finset (Fin r)).filter fun x=>a≤x.val)=univ.image e := by
        ext x
        simp only [mem_filter,mem_univ,true_and,mem_image]
        constructor
        · intro hx
          refine ⟨⟨x.val-a,by have h := x.isLt; omega⟩,Fin.ext ?_⟩
          change a+(x.val-a)=x.val
          omega
        · rintro ⟨i,rfl⟩
          change a≤a+i.val
          omega
      rw [hh,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]
    exact (card_le_card hsub).trans_eq hSet
  have hj : 0<j := by
    obtain ⟨p,l,q,hL,hB⟩ := (native_pgw_seed_support_mem _ _ _ _).mp hA
    have hl : l∈F.ls := by rw [hL]; simp
    have h4 := F.hLengths l hl
    have hFit : 0+p.sum+l≤r := by
      have hFit : p.sum+l≤F.ls.sum := by rw [hL,List.sum_append,List.sum_cons]; omega
      simpa only [Nat.zero_add] using hFit.trans (F.hD.1.trans F.hR)
    have hC := native_pgw_interval_card r (0+p.sum) l hFit
    rw [←hB,hJ] at hC
    omega
  omega

#print axioms native_pgw_chart_catalogue_images
#print axioms native_pgw_interval_fits_of_entered
end
end JSP960.CriticalQuery.FixedSample

