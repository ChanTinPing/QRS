module

public import CriticalQueryActualLateNativeCyclicPGWSeedRankOrder
public import CriticalQueryTrueResidualForestNativeCorePlantedNoExtraCount
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
open scoped Classical
noncomputable section

private theorem native_seed_rank_map_trans {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (u : List X) (v : List Y) (dx : X) (dy : Y) (f : X→Y) (E : Finset (ℕ×ℕ))
    (hE : ∀ p∈E,p.1<u.length∧p.2<u.length)
    (hLabel : ∀ i<u.length,f (u.getD i dx)=v.getD i dy) :
    (forestPlantedMapPairs u dx E).image (Prod.map f f)=forestPlantedMapPairs v dy E := by
  unfold forestPlantedMapPairs
  rw [image_image]
  refine image_congr ?_
  intro p hp
  exact Prod.ext (hLabel _ (hE p hp).1) (hLabel _ (hE p hp).2)

variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 8200000 in
theorem native_cyclic_seed_pair_rank_match {r : ℕ} (dr : Fin r) (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : List V) (du : V) (ls : List ℕ)
    (hu : u.Nodup) (hv : v.Nodup) (hSupp : u.toFinset=v.toFinset) (hFit : u.length≤r)
    (hLen : v.length=ls.sum)
    (hAdj : ∀ i j : ℕ,∀ hi : i<v.length,∀ hj : j<v.length,
      G.Adj v[i] v[j]↔(i,j)∈nativeCyclicCanonicalSeedPairs 0 ls) :
    let E := literalInducedPairs G u.toFinset
    let R := forestPlantedSeedOrdinalPairs u du E
    let S := nativeCyclicCanonicalSeedPairs 0 ls
    ∃ rs rt : List (Fin r),rs.Nodup ∧ rt.Nodup ∧ rs.length=u.length ∧ rt.length=ls.sum ∧
      rs.toFinset=rt.toFinset ∧ (∀ p∈R,p.1<rs.length∧p.2<rs.length) ∧
      (∀ p∈S,p.1<rt.length∧p.2<rt.length) ∧
      forestPlantedMapPairs rs dr R=forestPlantedMapPairs rt dr S ∧
      nativePairsWellFormed (forestPlantedMapPairs rs dr R) := by
  intro E R S
  obtain ⟨rs,rt,hNS,hNT,hS,hT,hST,hRank,hL₁,hL₂⟩ :=
    native_same_set_root_rank_lists r u v du hu hv hSupp hFit
  let f (i : Fin r) := u.getD i.val du
  let F := Prod.map f f
  have hR (p : ℕ×ℕ) (hp : p∈R) : p.1<rs.length∧p.2<rs.length := by
    obtain ⟨hA,hB⟩ := mem_product.mp (mem_filter.mp hp).1
    rw [hS]
    exact ⟨mem_range.mp hA,mem_range.mp hB⟩
  have hS' (p : ℕ×ℕ) (hp : p∈S) : p.1<rt.length∧p.2<rt.length := by
    have h := native_pgw_seed_bounds 0 ls p.1 p.2 hp
    rw [hT,hLen]
    simpa only [Nat.zero_add] using And.intro h.2.1 h.2.2.2
  have hE (p : V×V) (hp : p∈E) : p.1∈u∧p.2∈u := by
    obtain ⟨hA,hB⟩ := mem_product.mp (mem_filter.mp hp).1
    exact ⟨List.mem_toFinset.mp hA,List.mem_toFinset.mp hB⟩
  have hF₁ : (forestPlantedMapPairs rs dr R).image F=E := by
    rw [native_seed_rank_map_trans rs u dr du f R hR]
    · exact forest_planted_seed_ordinal_pairs_exact u du E hE
    · intro i hi
      have he : rs.getD i dr=rs[i]'hi := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
      rw [he]
      exact hL₁ i hi
  have hF₂ : (forestPlantedMapPairs rt dr S).image F=E := by
    rw [native_seed_rank_map_trans rt v dr du f S hS']
    · have h := native_forest_seed_word_pairs G v du ls hLen hAdj
      change _=S at h
      rw [←h,←hSupp]
      exact forest_planted_seed_ordinal_pairs_exact v du E (fun p hp=>by
        have h' := hE p hp
        constructor
        · exact List.mem_toFinset.mp (hSupp ▸ List.mem_toFinset.mpr h'.1)
        · exact List.mem_toFinset.mp (hSupp ▸ List.mem_toFinset.mpr h'.2))
    · intro i hi
      have he : rt.getD i dr=rt[i]'hi := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
      rw [he]
      exact hL₂ i hi
  have hInj {x y : Fin r} (hx : x∈rs.toFinset) (hy : y∈rs.toFinset) (h : f x=f y) : x=y := by
    have hX := hRank x (List.mem_toFinset.mp hx)
    have hY := hRank y (List.mem_toFinset.mp hy)
    unfold f at h
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hX,
      List.getElem?_eq_getElem hY,Option.getD_some,Option.getD_some] at h
    exact Fin.ext (hu.getElem_inj_iff.mp h)
  let C := forestPlantedMapPairs rs dr R
  let D := forestPlantedMapPairs rt dr S
  have hGeom₁ (p : Fin r×Fin r) (hp : p∈C) : p.1∈rs.toFinset∧p.2∈rs.toFinset :=
    forest_planted_map_pairs_support rs dr R hR p hp
  have hGeom₂ (p : Fin r×Fin r) (hp : p∈D) : p.1∈rs.toFinset∧p.2∈rs.toFinset := by
    rw [hST]
    exact forest_planted_map_pairs_support rt dr S hS' p hp
  have hPair {p q : Fin r×Fin r} (hp : p.1∈rs.toFinset∧p.2∈rs.toFinset)
      (hq : q.1∈rs.toFinset∧q.2∈rs.toFinset) (he : F p=F q) : p=q :=
    Prod.ext (hInj hp.1 hq.1 (congrArg Prod.fst he)) (hInj hp.2 hq.2 (congrArg Prod.snd he))
  have hIso : C=D := by
    ext p
    constructor
    · intro hp
      have hI : F p∈E := hF₁ ▸ mem_image_of_mem F hp
      obtain ⟨q,hq,he⟩ := mem_image.mp (hF₂.symm ▸ hI)
      exact (hPair (hGeom₂ q hq) (hGeom₁ p hp) he) ▸ hq
    · intro hp
      have hI : F p∈E := hF₂ ▸ mem_image_of_mem F hp
      obtain ⟨q,hq,he⟩ := mem_image.mp (hF₁.symm ▸ hI)
      exact (hPair (hGeom₁ q hq) (hGeom₂ p hp) he) ▸ hq
  refine ⟨rs,rt,hNS,hNT,hS,hT.trans hLen,hST,hR,hS',hIso,?_⟩
  intro x y hp
  have hI : (f x,f y)∈E := hF₁ ▸ mem_image_of_mem F hp
  have hW := native_well_formed_literal_pairs G u.toFinset _ _ hI
  refine ⟨fun he=>hW.1 (congrArg f he),?_⟩
  have hBack : F (y,x)∈E := hW.2
  obtain ⟨q,hq,he⟩ := mem_image.mp (hF₁.symm ▸ hBack)
  have hx := hGeom₁ (x,y) hp
  exact (hPair (p:=q) (q:=(y,x)) (hGeom₁ q hq) ⟨hx.2,hx.1⟩ he) ▸ hq

#print axioms native_cyclic_seed_pair_rank_match
end
end JSP960.CriticalQuery.FixedSample
