module

public import CriticalQueryActualLateNativeCyclicPGWPhysicalRoots
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem native_pgw_core_shift (b o : ℕ) (ls : List ℕ) (i j : ℕ) :
    (b+i,b+j)∈nativeCyclicCanonicalSeedPairs (b+o) ls ↔
      (i,j)∈nativeCyclicCanonicalSeedPairs o ls := by
  induction ls generalizing o with
  | nil => simp [nativeCyclicCanonicalSeedPairs]
  | cons a ls ih =>
    change (b+i,b+j)∈nativePGWRingBlock (b+o) a∪nativeCyclicCanonicalSeedPairs (b+o+a) ls ↔
      (i,j)∈nativePGWRingBlock o a∪nativeCyclicCanonicalSeedPairs (o+a) ls
    have hRing : (b+i,b+j)∈nativePGWRingBlock (b+o) a ↔ (i,j)∈nativePGWRingBlock o a := by
      simp only [native_pgw_ring_block_mem,Nat.add_assoc,Nat.add_left_cancel_iff]
    simp only [mem_union,Nat.add_assoc,ih,hRing]

private theorem native_pgw_core_tail (k : ℕ) (ls : List ℕ) (i j : ℕ) (hi : k ≤ i) (hj : k ≤ j) :
    (i,j)∈nativeCyclicCanonicalSeedPairs 0 (k::ls) ↔
      (i-k,j-k)∈nativeCyclicCanonicalSeedPairs 0 ls := by
  change (i,j)∈nativePGWRingBlock 0 k∪nativeCyclicCanonicalSeedPairs (0+k) ls ↔_
  rw [Nat.zero_add,mem_union]
  have hn : (i,j)∉nativePGWRingBlock 0 k := fun h=>by
    have h' := native_pgw_ring_endpoints 0 k i j h
    omega
  simp only [hn,false_or]
  have h := native_pgw_core_shift k 0 ls (i-k) (j-k)
  rw [Nat.add_zero,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj] at h
  exact h

private theorem native_pgw_core_first (k : ℕ) (ls : List ℕ) (i j : ℕ) (hi : i<k) :
    (i,j)∈nativeCyclicCanonicalSeedPairs 0 (k::ls) ↔ (i,j)∈nativePGWRingBlock 0 k := by
  change (i,j)∈nativePGWRingBlock 0 k∪nativeCyclicCanonicalSeedPairs (0+k) ls ↔_
  rw [Nat.zero_add,mem_union]
  have hn : (i,j)∉nativeCyclicCanonicalSeedPairs k ls := fun h=>by
    have he := native_pgw_seed_bounds k ls i j h
    omega
  simp [hn]

private theorem native_pgw_core_cross (k : ℕ) (ls : List ℕ) (i j : ℕ)
    (h : i<k ∧ k ≤ j ∨ j<k ∧ k ≤ i) :
    (i,j)∉nativeCyclicCanonicalSeedPairs 0 (k::ls) := by
  change (i,j)∉nativePGWRingBlock 0 k∪nativeCyclicCanonicalSeedPairs (0+k) ls
  rw [Nat.zero_add]
  intro hm
  rcases mem_union.mp hm with hm|hm
  · have hh := native_pgw_ring_endpoints 0 k i j hm
    omega
  · have hh := native_pgw_seed_bounds k ls i j hm
    omega

def NativePhysicalSeedWord (G : SimpleGraph V) (C : List (Finset V)) (u : List V) : Prop :=
  u.Nodup  ∧  u.toFinset=C.toFinset.biUnion id  ∧  u.length=(C.map Finset.card).sum  ∧ 
    ∀ (i j : ℕ) (hi : i<u.length) (hj : j<u.length),
      G.Adj u[i] u[j] ↔ (i,j)∈nativeCyclicCanonicalSeedPairs 0 (C.map Finset.card)

omit [Fintype V] in
set_option maxHeartbeats 9700000 in
theorem native_physical_seed_word_ordered (G : SimpleGraph V) (C : List (Finset V))
    (hCycles : ∀ A∈C,forestChordlessCycleSupport G A)
    (hDis : C.Pairwise (fun A B=>Disjoint A B))
    (hCross : C.Pairwise (fun A B=>∀ x∈A,∀ y∈B,¬G.Adj x y)) :
    ∃ u,NativePhysicalSeedWord G C u := by
  induction C with
  | nil => exact ⟨[],by simp [NativePhysicalSeedWord]⟩
  | cons A C ih =>
    obtain ⟨hDisA,hDis'⟩ := List.pairwise_cons.mp hDis
    obtain ⟨hNoA,hNo'⟩ := List.pairwise_cons.mp hCross
    obtain ⟨v,hv,hvU,hvLen,hvAdj⟩ := ih (fun B hB=>hCycles B (List.mem_cons_of_mem _ hB)) hDis' hNo'
    obtain ⟨m,hM,e,hE,hRing⟩ := native_physical_root_word G A (hCycles A List.mem_cons_self)
    let k := m+1
    let u := List.ofFn e
    have hU : u.toFinset=A := by
      rw [←hE]
      ext x
      simp only [List.mem_toFinset,u,List.mem_ofFn,mem_image,mem_univ,true_and]
    have hu : u.Nodup := List.nodup_ofFn.mpr e.injective
    have hLen : u.length=k := List.length_ofFn
    have hN (x : V) (hu : x∈u) (hv : x∈v) : False := by
      have hf : x∈A := hU ▸ List.mem_toFinset.mpr hu
      have hg : x∈C.toFinset.biUnion id := hvU ▸ List.mem_toFinset.mpr hv
      obtain ⟨B,hBC,hB⟩ := mem_biUnion.mp hg
      exact disjoint_left.mp (hDisA B (List.mem_toFinset.mp hBC)) hf hB
    have hNv : u.Disjoint v := fun _ h₁ h₂=>hN _ h₁ h₂
    have hNO (x y : V) (hx : x∈u) (hy : y∈v) : ¬G.Adj x y := by
      have hf : x∈A := hU ▸ List.mem_toFinset.mpr hx
      have hg : y∈C.toFinset.biUnion id := hvU ▸ List.mem_toFinset.mpr hy
      obtain ⟨B,hBC,hB⟩ := mem_biUnion.mp hg
      exact hNoA B (List.mem_toFinset.mp hBC) x hf y hB
    refine ⟨u++v,hu.append hv hNv,?_,?_,?_⟩
    · rw [List.toFinset_append,hU,hvU,List.toFinset_cons,biUnion_insert,id_eq]
    · rw [List.length_append,hLen,hvLen,List.map_cons,List.sum_cons,hM]
    · intro i j hi hj
      have hi' : i<k+v.length := by simpa only [List.length_append,hLen] using hi
      have hj' : j<k+v.length := by simpa only [List.length_append,hLen] using hj
      have hFirst (i : ℕ) (hi : i<(u++v).length) (hk : i<k) :
          (u++v)[i]'hi=e ⟨i,hk⟩ := by
        rw [List.getElem_append_left (show i<u.length from hLen.symm ▸ hk)]
        exact List.getElem_ofFn _
      have hTail (i : ℕ) (hi : i<(u++v).length) (hk : k ≤ i) :
          (u++v)[i]'hi=v[i-k]'(by rw [List.length_append,hLen] at hi;omega) := by
        have hh : u.length ≤ i := by rw [hLen]; exact hk
        have h := List.getElem_append_right (as:=u) (bs:=v) hh (h₂:=hi)
        simpa only [hLen] using h
      have hCons : (A::C).map Finset.card=k::C.map Finset.card := by simp [hM,k]
      rw [hCons]
      by_cases h1 : i<k <;> by_cases h2 : j<k
      · rw [hFirst i hi h1,hFirst j hj h2,native_pgw_core_first k _ i j h1]
        exact hRing ⟨i,h1⟩ ⟨j,h2⟩
      · rw [hFirst i hi h1,hTail j hj (by omega)]
        have hm1 : e ⟨i,h1⟩∈u := List.mem_ofFn.mpr ⟨⟨i,h1⟩,rfl⟩
        have hm2 : v[j-k]'(by omega)∈v := List.mem_of_getElem rfl
        exact iff_of_false (hNO _ _ hm1 hm2) (native_pgw_core_cross k _ i j (Or.inl ⟨h1,by omega⟩))
      · rw [hTail i hi (by omega),hFirst j hj h2]
        have hm1 : v[i-k]'(by omega)∈v := List.mem_of_getElem rfl
        have hm2 : e ⟨j,h2⟩∈u := List.mem_ofFn.mpr ⟨⟨j,h2⟩,rfl⟩
        exact iff_of_false (fun h=>hNO _ _ hm2 hm1 h.symm)
          (native_pgw_core_cross k _ i j (Or.inr ⟨h2,by omega⟩))
      · rw [hTail i hi (by omega),hTail j hj (by omega),native_pgw_core_tail k _ i j (by omega) (by omega)]
        exact hvAdj _ _ (by omega) (by omega)

#print axioms native_physical_seed_word_ordered
end
end JSP960.CriticalQuery.FixedSample
