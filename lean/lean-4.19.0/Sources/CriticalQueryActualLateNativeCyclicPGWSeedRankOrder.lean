module

public import CriticalQueryActualLateNativeCyclicPGWCleanSeedChart
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem native_same_set_order_equiv (u v : List V) (hu : u.Nodup) (hv : v.Nodup)
    (h : u.toFinset=v.toFinset) :
    ∃ f : Fin u.length≃Fin v.length,∀ i,u.get i=v.get (f i) := by
  have hExists (i : Fin u.length) : ∃ j : Fin v.length,u.get i=v.get j := by
    have hM : u.get i∈u.toFinset := List.mem_toFinset.mpr (List.mem_of_getElem rfl)
    rw [h] at hM
    obtain ⟨j,hJ,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hM)
    exact ⟨⟨j,hJ⟩,he.symm⟩
  let f (i : Fin u.length) := (hExists i).choose
  have hf (i : Fin u.length) : u.get i=v.get (f i) := (hExists i).choose_spec
  have hInj : Function.Injective f := by
    intro x y h
    exact hu.get_inj_iff.mp ((hf x).trans (h ▸ (hf y).symm))
  have hSur : Function.Surjective f := by
    intro j
    have hMem : v.get j∈v.toFinset := List.mem_toFinset.mpr (List.mem_of_getElem rfl)
    rw [←h] at hMem
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hMem)
    exact ⟨⟨i,hi⟩,hv.get_inj_iff.mp ((hf ⟨i,hi⟩).symm.trans he)⟩
  exact ⟨Equiv.ofBijective f ⟨hInj,hSur⟩,hf⟩

theorem native_forest_seed_word_pairs (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : List V) (d : V) (ls : List ℕ) (hLen : u.length=ls.sum)
    (h : ∀ i j : ℕ,∀ hi : i<u.length,∀ hj : j<u.length,
      G.Adj u[i] u[j]↔(i,j)∈nativeCyclicCanonicalSeedPairs 0 ls) :
    forestPlantedSeedOrdinalPairs u d (literalInducedPairs G u.toFinset)=
      nativeCyclicCanonicalSeedPairs 0 ls := by
  ext ⟨i,j⟩
  unfold forestPlantedSeedOrdinalPairs
  constructor
  · intro hm
    obtain ⟨hB,hAdj⟩ := mem_filter.mp hm
    obtain ⟨hi,hj⟩ := (mem_product.mp hB)
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hG := (mem_filter.mp hAdj).2
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',
      List.getElem?_eq_getElem hj'] at hG
    exact (h i j hi' hj').mp hG
  · intro hm
    have hB := native_pgw_seed_bounds 0 ls i j hm
    rw [Nat.zero_add,←hLen] at hB
    have hG := (h i j hB.2.1 hB.2.2.2).mpr hm
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hB.2.1,mem_range.mpr hB.2.2.2⟩,?_⟩
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hB.2.1,
      List.getElem?_eq_getElem hB.2.2.2]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_of_getElem rfl),
      List.mem_toFinset.mpr (List.mem_of_getElem rfl)⟩,hG⟩

set_option maxHeartbeats 5200000 in
theorem native_same_set_root_rank_lists (r : ℕ) (u v : List V) (du : V)
    (hu : u.Nodup) (hv : v.Nodup) (hSupp : u.toFinset=v.toFinset) (hFit : u.length≤r) :
    ∃ rs rt : List (Fin r),rs.Nodup ∧ rt.Nodup ∧ rs.length=u.length ∧ rt.length=v.length ∧
      rs.toFinset=rt.toFinset ∧
      (∀ x∈rs,x.val<u.length) ∧
      (∀ i : ℕ,∀ hi : i<rs.length,u.getD (rs[i].val) du=u.getD i du) ∧
      (∀ i : ℕ,∀ hi : i<rt.length,u.getD (rt[i].val) du=v.getD i du) := by
  obtain ⟨f,hf⟩ := native_same_set_order_equiv v u hv hu hSupp.symm
  let x := fun i : Fin u.length=>Fin.castLE hFit i
  let y := fun i : Fin v.length=>x (f i)
  let rs := List.ofFn x
  let rt := List.ofFn y
  have hx : Function.Injective x := Fin.castLE_injective hFit
  have hy : Function.Injective y := hx.comp f.injective
  have hs : rs.length=u.length := List.length_ofFn
  have ht : rt.length=v.length := List.length_ofFn
  have hS (i : ℕ) (hi : i<rs.length) : (rs[i]'hi).val=i := by
    simp [rs,List.getElem_ofFn,x]
  have hT (i : ℕ) (hi : i<rt.length) :
      rt[i]'hi=x (f ⟨i,ht ▸ hi⟩) := by
    simp [rt,List.getElem_ofFn,y]
  refine ⟨rs,rt,List.nodup_ofFn.mpr hx,List.nodup_ofFn.mpr hy,hs,ht,?_,?_,?_,?_⟩
  · ext a
    simp only [List.mem_toFinset,rs,rt,List.mem_ofFn,y]
    exact ⟨fun ⟨j,hJ⟩=>⟨f.symm j,by rw [f.apply_symm_apply]; exact hJ⟩,
      fun ⟨j,hJ⟩=>⟨f j,hJ⟩⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact i.isLt
  · intro i hi
    rw [hS i hi]
  · intro i hi
    rw [hT i hi,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (show i<v.length from ht ▸ hi)]
    have hh : (x (f ⟨i,ht ▸ hi⟩)).val<u.length := (f ⟨i,ht ▸ hi⟩).isLt
    rw [List.getElem?_eq_getElem hh]
    exact (hf ⟨i,ht ▸ hi⟩).symm

#print axioms native_same_set_order_equiv
#print axioms native_forest_seed_word_pairs
#print axioms native_same_set_root_rank_lists
end
end JSP960.CriticalQuery.FixedSample
