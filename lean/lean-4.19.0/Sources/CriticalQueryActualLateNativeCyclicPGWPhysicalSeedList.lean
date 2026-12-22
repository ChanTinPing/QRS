module

public import CriticalQueryActualLateNativeCyclicPGWPhysicalRoots
public import CriticalQueryActualLateNativeCyclicPGWCleanPacketLaw
public import CriticalQueryActualLateNativeReferenceForestAtomPGWCountProfile
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem native_list_count_finite_sizes (S : Finset (Finset V)) (k : ℕ) :
    (S.toList.map Finset.card).count k=(S.filter (fun U=>U.card=k)).card := by
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
    ←List.toFinset_card_of_nodup (S.nodup_toList.filter _),List.toFinset_filter]
  congr 1
  ext C
  simp

set_option maxHeartbeats 6200000 in
theorem native_physical_ring_seed_list
    (G : SimpleGraph V) (r L T : ℕ) (σ : ℝ) (w : ForestCorePacket V)
    (h : NativeCyclicCleanPacket G (nativePGWCatalog L) σ w)
    (hr : (nativePacketSeed w).card<r) (ht : (nativePacketSeed w).card≤T) :
    let S := forestCorePacketNonzero w
    let u := nativePhysicalCyclicProfile r L w
    nativeCyclicCanonicalSeedLegal u T ∧
    (nativeCyclicCanonicalSeedList u).sum=(nativePacketSeed w).card ∧
    ∃ C : List (Finset V), C.Nodup ∧ C.toFinset=S ∧
      C.map Finset.card=nativeCyclicCanonicalSeedList u := by
  intro S u
  have hL (C : Finset V) (hc : C∈S) : C.card∈nativePGWCatalog L := (mem_filter.mp (h.2.1 hc)).2.1
  have hsum : (nativePacketSeed w).card=(∑ C∈S,C.card) := card_biUnion h.2.2.1
  have hS : S.card≤(nativePacketSeed w).card := by
    rw [hsum]
    have h := sum_le_sum (s:=S) (f:=fun _=>1) (g:=Finset.card) (fun C hC=>?_)
    · simpa using h
    · change 1≤C.card
      obtain ⟨k,_,hk⟩ := mem_image.mp (hL C hC)
      omega
  have hu (i : Fin L) : u i=some ⟨(S.filter (fun U=>U.card=i.val+4)).card,
      ((card_filter_le _ _).trans hS).trans_lt hr⟩ := by
    change nativePoissonSaturate r _=_
    unfold nativePoissonSaturate
    rw [dite_eq_left (((card_filter_le _ _).trans hS).trans_lt hr)]
  have hPerm : (S.toList.map Finset.card).Perm (nativeCyclicCanonicalSeedList u) := by
    apply List.perm_iff_count.mpr
    intro k
    by_cases hk : k∈nativePGWCatalog L
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      let j : Fin L:=⟨i,mem_range.mp hi⟩
      change (S.toList.map Finset.card).count (j.val+4)=(nativeCyclicCanonicalSeedList u).count (j.val+4)
      rw [native_list_count_finite_sizes,native_pgw_seed_list_exact_count,hu j]
      rfl
    · have h1 : k∉S.toList.map Finset.card := by
        rintro hz
        obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hz
        exact hk (hL C (Finset.mem_toList.mp hC))
      have h2 : k∉nativeCyclicCanonicalSeedList u := fun hz=>hk (native_pgw_seed_lengths_exact u k hz).2
      rw [List.count_eq_zero_of_not_mem h1,List.count_eq_zero_of_not_mem h2]
  obtain ⟨C,hC,hWord⟩ := native_list_reorder_from_colour Finset.card S.toList (nativeCyclicCanonicalSeedList u) hPerm
  have hND := hC.nodup_iff.mpr S.nodup_toList
  have hSupport : C.toFinset=S := by
    ext X
    exact (List.mem_toFinset.trans hC.mem_iff).trans Finset.mem_toList
  have hLength : (nativeCyclicCanonicalSeedList u).sum=(nativePacketSeed w).card := by
    rw [←hWord,←List.sum_toFinset Finset.card hND,hSupport,hsum]
  refine ⟨⟨fun i=>by rw [hu]; simp,hLength.trans_le hr.le,hLength.trans_le ht⟩,hLength,?_⟩
  exact ⟨C,hND,hSupport,hWord⟩

#print axioms native_physical_ring_seed_list
end
end JSP960.CriticalQuery.FixedSample
