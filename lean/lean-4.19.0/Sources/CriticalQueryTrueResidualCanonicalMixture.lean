module

public import CriticalQueryTrueResidualSliceMixture
public import CriticalQueryTrueResidualComponentRestriction
public import CriticalQueryTrueResidualPaddedMoment
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
private theorem sliceMean_congr_fiber (U : Finset V) (k : ℕ) (f g : Finset V→ℝ)
    (h : ∀ S∈U.powersetCard k,f S=g S) : sliceMean U k f=sliceMean U k g := by
  unfold sliceMean
  rw [sum_congr rfl h]

private theorem pathMean_arrivalPoint (z : Arrival (V:=V)) (f : Arrival (V:=V)→ℝ) :
    pathMean (arrivalPointLaw z) f=f z := by
  classical
  unfold pathMean
  rw [sum_eq_single z]
  · simp [arrivalPointLaw]
  · intro x _ hx; simp [arrivalPointLaw,hx]
  · simp

set_option maxHeartbeats 1500000 in
/-- Exact true mixture identity: the count on the actual component
tape is the truncated FIFO count under the one original fixed-size
retained sample. The induction uses the genuine conditional child-set
fiber and keeps the exact remaining quota at each step. -/
theorem canonical_component_tape_mean
    (G : SimpleGraph V) [DecidableRel G.Adj] (T₀ : CanonicalCursor V)
    (n : ℕ) (h : List (Arrival (V:=V))) (f : ℕ→ℝ) :
    let T := canonicalHistory G T₀ h
    pathMean (pathLaw (trueComponentKernel G T₀) h n)
      (fun w=>f (aliveCount (fun o : Arrival (V:=V)=>o≠none) n w)) =
      sliceMean T.state.unseen T.quota (fun S=>f (fixedSampleComponentPops G S n T.state)) := by
  classical
  dsimp only
  induction n generalizing h f with
  | zero =>
    simp only [aliveCount,fixedSampleComponentPops,pathMean,←sum_mul,(pathLaw _ _ _).total,one_mul]
    exact (sliceMean_const _ _ (canonicalHistory G T₀ h).valid _).symm
  | succ n ih =>
    let K := trueComponentKernel G T₀
    let T := canonicalHistory G T₀ h
    let U := T.state.unseen
    let q := T.quota
    cases hQ : T.state.queue.current with
    | nil =>
      have hk : K h=arrivalPointLaw none := ite_eq_right (not_not.mpr hQ)
      have hT : canonicalHistory G T₀ (none::h)=T := by
        change canonicalAdvance G T none=T
        simp [canonicalAdvance,hQ]
      erw [pathLaw,pathMean_join_exact,show trueComponentKernel G T₀ h=arrivalPointLaw none from hk]
      change pathMean (arrivalPointLaw none) (fun o=>pathMean (pathLaw K (o::h) n)
        (fun w=>f (aliveCount (fun a : Arrival (V:=V)=>a≠none) (n+1) (o,w)))) = _
      rw [pathMean_arrivalPoint]
      simp only [aliveCount,ne_eq,not_true_eq_false,ite_false,zero_add]
      rw [ih (none::h) f,hT]
      change sliceMean U q (fun S=>f (fixedSampleComponentPops G S n T.state))=
        sliceMean U q (fun S=>f (fixedSampleComponentPops G S (n+1) T.state))
      cases n <;> simp [fixedSampleComponentPops,hQ]
    | cons x L =>
      let B := hostHits G x U
      let A (H : Finset V) := canonicalAdvance G T (some (.inl H))
      let g (H S : Finset V) := f (1+fixedSampleComponentPops G S n (A H).state)
      have hk : K h=arrivalLaw G (canonicalArrival T) := ite_eq_left (show T.state.queue.current≠[] from by simp [hQ])
      change pathMean (pathLaw K h (n+1)) _ =
        sliceMean U q (fun S=>f (fixedSampleComponentPops G S (n+1) T.state))
      erw [pathLaw,pathMean_join_exact,hk]
      change pathMean (arrivalLaw G (canonicalArrival T)) (fun o=>pathMean (pathLaw K (o::h) n)
        (fun w=>f (aliveCount (fun a : Arrival (V:=V)=>a≠none) (n+1) (o,w)))) = _
      rw [canonicalArrival,hQ,arrivalLaw,pathMean_mapLaw]
      simp only [Function.comp_def,aliveCount,ne_eq,Option.some_ne_none,not_false_eq_true,ite_true]
      have hY (H : Finset V) :
          pathMean (pathLaw K (some (.inl H)::h) n)
            (fun w=>f (1+aliveCount (fun o : Arrival (V:=V)=>o≠none) n w)) =
          sliceMean (A H).state.unseen (A H).quota (g H) :=
        ih (some (.inl H)::h) (fun k=>f (1+k))
      simp_rw [hY]
      have hValid (S : Finset V) (hS : S∈U.powersetCard q) :
          let H := S∩B
          (A H).state=actualPop G T.state x H.toList ∧
          (A H).quota=q-H.card := by
        have hF := mem_powersetCard.mp hS
        let H := S∩B
        have hQuota : (S∩U).card=q := by rw [inter_eq_left.mpr hF.1,hF.2]
        have hV : H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
            T.quota-H.card≤(T.state.unseen\hostHits G x T.state.unseen).card := by
          change H⊆B ∧ H.card≤q ∧ q-H.card≤(U\B).card
          refine ⟨inter_subset_right,?_⟩
          rw [←hQuota]
          change (S∩B).card≤(S∩U).card ∧ (S∩U).card-(S∩B).card≤(U\B).card
          rw [←intersection_quota_batch S U B (filter_subset _ _)]
          exact ⟨card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _)),card_le_card inter_subset_right⟩
        change (A H).state=actualPop G T.state x H.toList ∧ (A H).quota=q-H.card
        simp only [A,canonicalAdvance,hQ,dite_eq_left hV,q]
        exact ⟨trivial,trivial⟩
      have hTower := true_slice_batch_tower U B q T.valid (filter_subset _ _) g
      calc
        _ = pathMean (trueReadSubset U q T.valid B) (fun H=>sliceMean (U\B) (q-H.card) (g H)) := by
          rw [trueReadSubset,pathMean_mapLaw,pathMean_mapLaw,pathMean_sliceLaw,pathMean_sliceLaw]
          apply sliceMean_congr_fiber
          intro S hS
          have hv := hValid S hS
          dsimp only at hv
          change sliceMean (A (S∩B)).state.unseen (A (S∩B)).quota (g (S∩B))=_
          rw [hv.1,hv.2]
          rfl
        _ = _ := by
          rw [←hTower]
          apply sliceMean_congr_fiber
          intro S hS
          have hv := hValid S hS
          dsimp only at hv
          change f (1+fixedSampleComponentPops G (S\B) n (A (S∩B)).state)=_
          rw [hv.1]
          congr 1
          exact (fixedSampleComponentPops_remove_batch G S n T.state x L hQ).symm

end
end JSP960.CriticalQuery.FixedSample
