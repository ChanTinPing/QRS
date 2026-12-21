module

public import CriticalQueryTrueResidualComponentGeometry
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

def fixedSampleComponentPops (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ→LiveState V→ℕ
  | 0,_ => 0
  | n+1,T =>
    match T.queue.current with
    | [] => 0
    | _::_ => 1+fixedSampleComponentPops G S n (fixedSampleComponentStep G S T)

theorem fixedSampleComponentPops_eq_min (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) (n : ℕ) (T : LiveState V)
    (hI : liveInvariant G S T) (hC : componentStateSafe G S v T) :
    fixedSampleComponentPops G S n T=
      min n ((rootedSampleComponent G S v).card-T.processed.card) := by
  induction n generalizing T with
  | zero => simp [fixedSampleComponentPops]
  | succ n ih =>
    cases hQ:T.queue.current with
    | nil =>
      have hA : active T.queue=[] := by simp [active,hQ,hI.2.2.2.2.2.2.2 hQ]
      have hD := true_empty_component_complete G S v T hI hC hA
      simp [fixedSampleComponentPops,hQ,hD]
    | cons x L =>
      have H := fixedSampleComponentStep_preserves G S v T hI hC
      dsimp only at H
      have hx : x∈oldActive T := by simp [oldActive,active,hQ]
      have hX : x∉T.processed := fun h=>disjoint_left.mp hI.2.2.2.1 hx h
      have hSum : (fixedSampleComponentStep G S T).processed.card=T.processed.card+1 := by
        simp only [fixedSampleComponentStep,hQ,actualPop,card_insert_of_not_mem hX]
      have hM : T.processed.card+1≤(rootedSampleComponent G S v).card := by
        have hC' := (card_le_card (show insert x T.processed⊆rootedSampleComponent G S v from
          insert_subset (hC.2.1 hx) hC.1))
        rwa [card_insert_of_not_mem hX] at hC'
      simp only [fixedSampleComponentPops,hQ,ih _ H.1 H.2.1,hSum]
      omega

theorem fixedSampleComponentPops_root_size (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) (hS : S⊆R) (v : V) (hv : v∈S) (n : ℕ) :
    fixedSampleComponentPops G S n (actualRestart (initialState R) v)=
      min n (rootedSampleComponent G S v).card := by
  have hI := restart_invariant G S (initialState R) (initial_invariant G R S hS)
    (x:=v) (by simp [initialState,active]) (by simpa [initialState] using ⟨hv,hS hv⟩) (by simp [initialState])
  have hC : componentStateSafe G S v (actualRestart (initialState R) v) := by
    simp only [componentStateSafe,actualRestart,initialState,oldActive,fifo_exact_restart,
      List.toFinset_cons,List.toFinset_nil,empty_subset,empty_union,mem_insert_self,true_and]
    exact ⟨singleton_subset_iff.mpr (rootedSampleComponent_root G S v hv),trivial⟩
  simpa [initialState,actualRestart] using fixedSampleComponentPops_eq_min G S v n _ hI hC

end
end JSP960.CriticalQuery.FixedSample
