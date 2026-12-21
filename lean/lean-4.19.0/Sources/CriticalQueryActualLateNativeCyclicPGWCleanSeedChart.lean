module

public import CriticalQueryActualLateNativeCyclicPGWPhysicalRootChart
public import CriticalQueryActualLateNativeCyclicPGWPhysicalSeedList
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
open scoped Classical
noncomputable section

private theorem native_list_pairwise_from_distinct {V : Type*} (P : V→V→Prop) (v : List V)
    (hN : v.Nodup) (h : ∀ x∈v,∀ y∈v,x≠y → P x y) : v.Pairwise P := by
  induction v with
  | nil => exact List.Pairwise.nil
  | cons a v ih =>
    obtain ⟨hA,hV⟩ := List.nodup_cons.mp hN
    refine List.pairwise_cons.mpr ⟨fun x hx=>h a List.mem_cons_self x (List.mem_cons_of_mem _ hx) ?_,
      ih hV (fun x hx y hy=>h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    rintro rfl
    exact hA hx

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A supported clean physical packet admits a canonical cyclic order of
its actual labels, with the same length counts and exactly the same seed
set. Both absence of chords and absence of cross-seed edges are literal. -/
theorem native_cyclic_clean_seed_chart
    (G : SimpleGraph V) (r L T : ℕ) (S : ℝ) (w : ForestCorePacket V)
    (h : NativeCyclicCleanPacket G (nativePGWCatalog L) S w)
    (hr : (nativePacketSeed w).card<r) (ht : (nativePacketSeed w).card≤T) :
    let c := nativePhysicalCyclicProfile r L w
    let ls := nativeCyclicCanonicalSeedList c
    nativeCyclicCanonicalSeedLegal c T ∧
    ∃ v : List V,v.Nodup ∧ v.toFinset=nativePacketSeed w ∧ v.length=ls.sum ∧
      ∀ (i j : ℕ) (hi : i<v.length) (hj : j<v.length),
        G.Adj v[i] v[j] ↔ (i,j)∈nativeCyclicCanonicalSeedPairs 0 ls := by
  intro c ls
  obtain ⟨hLeg,_,C,hND,hS,hM⟩ := native_physical_ring_seed_list G r L T S w h hr ht
  have hMem (A : Finset V) (ha : A∈C) : A∈forestCorePacketNonzero w :=
    hS ▸ List.mem_toFinset.mpr ha
  have hCycle (A : Finset V) (ha : A∈C) : forestChordlessCycleSupport G A :=
    (mem_filter.mp (h.2.1 (hMem A ha))).2.2
  have hDis : C.Pairwise (fun A B=>Disjoint A B) := native_list_pairwise_from_distinct _ C hND
    (fun A ha B hb hab=>h.2.2.1 (hMem A ha) (hMem B hb) hab)
  have hNo : C.Pairwise (fun A B=>∀ x∈A,∀ y∈B,¬G.Adj x y) := native_list_pairwise_from_distinct _ C hND
    (fun A ha B hb hab=>h.2.2.2.1 A (hMem A ha) B (hMem B hb) hab)
  obtain ⟨v,hN,hU,hLen,hChart⟩ := native_physical_seed_word_ordered G C hCycle hDis hNo
  rw [hM] at hLen hChart
  refine ⟨hLeg,v,hN,?_,hLen,hChart⟩
  rw [hU,hS]
  rfl

theorem native_clean_packet_catalogue_change
    (G : SimpleGraph V) (hTF : NoTriangle G) (M r : ℕ) (S : ℝ) :
    let K := (range (M+1)).filter (fun l=>3≤l)
    let K' := nativePGWCatalog (M-3)
    (forestCoreNativeActivity G K r=forestCoreNativeActivity G K' r) ∧
    (NativeCyclicCleanPacket G K S=NativeCyclicCleanPacket G K' S) := by
  intro K K'
  have he : forestCoreCatalogLengths G K=forestCoreCatalogLengths G K' :=
    native_cyclic_catalogue_remove_three G hTF M
  refine ⟨?_,?_⟩
  · funext w
    unfold forestCoreNativeActivity
    rw [he]
  · funext w
    unfold NativeCyclicCleanPacket
    rw [he]

#print axioms native_cyclic_clean_seed_chart
end
end JSP960.CriticalQuery.FixedSample
