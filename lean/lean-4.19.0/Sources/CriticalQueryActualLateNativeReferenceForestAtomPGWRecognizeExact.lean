module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWRecognize
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable SimpleGraph
open scoped Classical
noncomputable section

/-- Containment of a simple cycle in a canonical ring implies equality of the
whole support: its two distinct neighbours exhaust the host's cyclic neighbours. -/
theorem native_pgw_cycle_fills_ring (o k m : ℕ) (hk : 3≤k) (hm : 3≤m+2)
    (e : Fin (m+2)↪ℕ) (hBox : ∀ i,o≤e i ∧ e i<o+(k+1))
    (hE : ∀ i,(e i,e (i+1))∈nativePGWRingBlock o (k+1)) :
    (univ.image e)=(range (k+1)).image (fun j=>o+j) := by
  let f : Fin (m+2)↪Fin (k+1) :=
    ⟨fun i=>⟨e i-o,by obtain ⟨_,hh⟩ := hBox i; omega⟩,fun i j he=>e.injective (by
      have h := congrArg (fun x : Fin (k+1)=>x.val) he
      change e i-o=e j-o at h
      have hi := (hBox i).1
      have hj := (hBox j).1
      omega)⟩
  have hVal (i : Fin (m+2)) : o+(f i).val=e i := by
    change o+(e i-o)=e i
    have hi := (hBox i).1
    omega
  have hW := native_pgw_ring_pairs_well_formed o (k+1) (by omega)
  have hN (i j : Fin (m+2)) (h : (e i,e j)∈nativePGWRingBlock o (k+1)) :
      f j=f i+1∨f j=f i-1 := by
    apply (native_pgw_seed_ring_neighbours o k hk (f i) (f j)).mp
    simpa only [hVal] using h
  have hClose (v : Fin (k+1)) (hV : ∃ i,f i=v) : ∃ i,f i=v+1 := by
    obtain ⟨i,rfl⟩ := hV
    have hA := hN i (i+1) (hE i)
    have hb : (e (i-1),e i)∈nativePGWRingBlock o (k+1) := by
      simpa only [sub_add_cancel] using hE (i-1)
    have hB := hN i (i-1) (hW _ _ hb).2
    rcases hA with h|h
    · exact ⟨i+1,h⟩
    · rcases hB with g|g
      · exact ⟨i-1,g⟩
      · exact ((forest_cycle_both_neighbors_distinct (m+2) hm i)
          (f.injective (h.trans g.symm))).elim
  have hAll (v : Fin (k+1)) : ∃ i,f i=v :=
    native_pgw_fin_successor_closed _ _ (f 0) ⟨0,rfl⟩ hClose v
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(f i).val,mem_range.mpr (f i).isLt,hVal i⟩
  · intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi⟩ := hAll ⟨j,mem_range.mp hj⟩
    refine mem_image.mpr ⟨i,mem_univ _,?_⟩
    rw [←hVal i,hi]

theorem native_pgw_observed_cycle_exact_seed (ls : List ℕ) (D : ForestPlantedOrdinalFrame)
    (hls : ∀ l∈ls,4≤l) (hD : ForestPlantedOrdinalParentGood ls.sum D) (hU : NativePGWUniqueParents ls.sum D)
    (m : ℕ) (hm : 3≤m+2) (e : Fin (m+2)↪ℕ)
    (hE : ∀ i,(e i,e (i+1))∈nativePGWDecoratedNatPairs ls D) :
    ∃ pre l post, ls=pre++l::post ∧
      (univ.image e)=(range l).image (fun j=>pre.sum+j) := by
  have hS := native_pgw_cycle_only_seed_ranks ls D hD hU m hm e hE
  have hs (i : Fin (m+2)) := (native_pgw_decorated_seed_tests ls D hD _ _ (hS i) (hS (i+1))).mp (hE i)
  obtain ⟨p,l,q,hL,hB⟩ := native_pgw_seed_cycle_is_one_block 0 ls m e hs
  have hLen : 4≤l := hls l (by rw [hL]; simp)
  cases l with
  | zero => omega
  | succ l =>
    refine ⟨p,l+1,q,hL,native_pgw_cycle_fills_ring p.sum l m (by omega) hm e ?_ ?_⟩
    · simpa only [Nat.zero_add] using hB
    · intro i
      have hi := hB i
      have hj := hB (i+1)
      simp only [Nat.zero_add] at hi hj
      exact (native_pgw_seed_ring_inside 0 ls p.sum (l+1) q p hL (by simp)
        _ _ hi.1 hi.2 hj.1 hj.2).mp (hs i)

#print axioms native_pgw_observed_cycle_exact_seed
end
end JSP960.CriticalQuery.FixedSample
