module

public import CriticalQueryActualLateNativeCyclicPGWCyclicRanks
public import CriticalQueryActualLateNativeCyclicPGWOrdinalHeight
public import CriticalQueryActualLateNativeCyclicPGWParentIntrinsic
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section

structure NativePgwGraphChart {r : ℕ} (G : SimpleGraph (Fin r)) where
  ls : List ℕ
  D : ForestPlantedOrdinalFrame
  hD : ForestPlantedOrdinalParentGood ls.sum D
  hU : NativePGWUniqueParents ls.sum D
  hR : D.known≤r
  hLengths : ∀ l∈ls,4≤l
  σ : Equiv.Perm (Fin r)
  hAdj : ∀ i j,G.Adj (σ i) (σ j)↔(i.val,j.val)∈nativePGWDecoratedNatPairs ls D

def nativePgwVertexOnCycle {r : ℕ} (G : SimpleGraph (Fin r)) (x : Fin r) : Prop :=
  ∃ m : ℕ,3≤m+2 ∧ ∃ e : Fin (m+2)↪Fin r,(∀ i,G.Adj (e i) (e (i+1))) ∧ x∈univ.image e

theorem NativePgwGraphChart.adj_rank {r : ℕ} {G : SimpleGraph (Fin r)}
    (F : NativePgwGraphChart G) (x y : Fin r) :
    G.Adj x y↔((F.σ.symm x).val,(F.σ.symm y).val)∈nativePGWDecoratedNatPairs F.ls F.D := by
  simpa only [Equiv.apply_symm_apply] using F.hAdj (F.σ.symm x) (F.σ.symm y)

set_option maxHeartbeats 5200000 in
theorem NativePgwGraphChart.cyclic_iff_seed {r : ℕ} {G : SimpleGraph (Fin r)}
    (F : NativePgwGraphChart G) (x : Fin r) :
    nativePgwVertexOnCycle G x↔(F.σ.symm x).val<F.ls.sum := by
  constructor
  · rintro ⟨m,hm,e,hAdj,hi⟩
    let f : Fin (m+2)↪ℕ:=⟨fun i=>(F.σ.symm (e i)).val,
      fun i j h=>e.injective (F.σ.symm.injective (Fin.ext h))⟩
    have hE (i : Fin (m+2)) : (f i,f (i+1))∈nativePGWDecoratedNatPairs F.ls F.D :=
      (F.adj_rank (e i) (e (i+1))).1 (hAdj i)
    obtain ⟨i,_,he⟩ := mem_image.mp hi
    rw [←he]
    exact native_pgw_cycle_only_seed_ranks F.ls F.D F.hD F.hU m hm f hE i
  · intro h
    obtain ⟨pre,l,post,he,hx₀,hx₁⟩ := native_pgw_seed_list_block F.ls (F.σ.symm x).val h
    have hl : l∈F.ls := by rw [he]; simp
    have h4 := F.hLengths l hl
    have hFit : pre.sum+l≤F.ls.sum := by rw [he,List.sum_append,List.sum_cons]; omega
    let m := l-2
    have hm : m+2=l := by unfold m; omega
    let e₀ : Fin (m+2)↪Fin r := ⟨fun i=>⟨pre.sum+i.val,by
      have hi := i.isLt
      have hs := F.hD.1
      have hr := F.hR
      omega⟩,fun i j h=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
    let e := e₀.trans F.σ.toEmbedding
    have hE (i j : Fin (m+2)) : G.Adj (e i) (e j)↔
        (pre.sum+i.val,pre.sum+j.val)∈nativePGWRingBlock pre.sum (m+2) := by
      rw [←hm] at he hFit
      change G.Adj (F.σ (e₀ i)) (F.σ (e₀ j))↔_
      rw [F.hAdj]
      change (pre.sum+i.val,pre.sum+j.val)∈nativePGWDecoratedNatPairs F.ls F.D↔_
      have hi := i.isLt
      have hj := j.isLt
      exact (native_pgw_decorated_seed_tests F.ls F.D F.hD (pre.sum+i.val) (pre.sum+j.val)
          (by omega) (by omega)).trans
        (native_pgw_seed_ring_inside 0 F.ls pre.sum (m+2) post pre he (by simp)
          (pre.sum+i.val) (pre.sum+j.val) (by omega) (by omega) (by omega) (by omega))
    have hMem : x∈univ.image e := by
      refine mem_image.mpr ⟨⟨(F.σ.symm x).val-pre.sum,by omega⟩,mem_univ _,?_⟩
      apply F.σ.symm.injective
      have hL : e ⟨(F.σ.symm x).val-pre.sum,by omega⟩ =
          F.σ (e₀ ⟨(F.σ.symm x).val-pre.sum,by omega⟩) := rfl
      rw [hL,F.σ.symm_apply_apply]
      apply Fin.ext
      change pre.sum+((F.σ.symm x).val-pre.sum)=(F.σ.symm x).val
      omega
    -- Reading the polygon in its literal ring order gives the simple cyclic witness.
    exact ⟨m,by omega,e,fun i=>(hE i (i+1)).2 (by
      unfold nativePGWRingBlock
      apply mem_biUnion.mpr
      refine ⟨i.val,mem_range.mpr i.isLt,?_⟩
      have hi : (i+1).val=(i.val+1)%(m+2) := by
        rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<m+2)]
      simp [hi]),hMem⟩

#print axioms NativePgwGraphChart.cyclic_iff_seed
end
end JSP960.CriticalQuery.FixedSample

