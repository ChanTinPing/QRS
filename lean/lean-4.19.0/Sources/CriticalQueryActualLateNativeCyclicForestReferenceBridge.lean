module

public import CriticalQueryActualLateNativeCyclicForestAverage
public import CriticalQueryActualLateNativeCyclicDebt
@[expose] public section

/-! Join the two conditional analyses through a common, labelled
ER conditioned to be a forest on the complement of the cyclic key.
The reference no-forest event is averaged on the reference, not
charged to a different physical sample. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

def nativeCycleConditionalTV (r : ℕ)
    (P : FiniteLaw (Finset (Fin r×Fin r)))
    (key : Finset (Fin r×Fin r)→NativeLabelledCycleBlock r)
    (ref : (C : NativeLabelledCycleBlock r)→FiniteLaw
      (Finset (nativeForestPositions r C×nativeForestPositions r C))) : ℝ :=
  pathMean (mapLaw P key) (fun C=>
    halfMassL1 (mapLaw (nativeFiniteKeyFibre P key C) (nativeMaskedForestRead r C)) (ref C))

theorem native_half_l1_symm {A : Type*} [Fintype A] (P Q : FiniteLaw A) :
    halfMassL1 P Q=halfMassL1 Q P := by
  unfold halfMassL1
  congr 1
  exact sum_congr rfl (fun a _=>abs_sub_comm _ _)

set_option maxHeartbeats 2900000 in
theorem native_cycle_forest_splice_through_reference
    (r : ℕ) (P Q : FiniteLaw (Finset (Fin r×Fin r)))
    (key : Finset (Fin r×Fin r)→NativeLabelledCycleBlock r)
    (ref : (C : NativeLabelledCycleBlock r)→FiniteLaw
      (Finset (nativeForestPositions r C×nativeForestPositions r C))) :
    halfMassL1 P Q≤
      eventProb P (fun E=>¬NativeCycleBlockClosed r (key E) E)+
      eventProb Q (fun E=>¬NativeCycleBlockClosed r (key E) E)+
      halfMassL1 (mapLaw P key) (mapLaw Q key)+
      nativeCycleConditionalTV r P key ref+nativeCycleConditionalTV r Q key ref := by
  classical
  let K := fun C=>mapLaw (ref C) (nativeCycleForestJoin r C)
  let A (P : FiniteLaw (Finset (Fin r×Fin r))) := applyFiniteRandomKernel (mapLaw P key) K
  have h (P : FiniteLaw (Finset (Fin r×Fin r))) :
      halfMassL1 P (A P)≤eventProb P (fun E=>¬NativeCycleBlockClosed r (key E) E)+
        nativeCycleConditionalTV r P key ref := by
    let B := nativeCycleForestRecoveredLaw r P key
    have hB := native_cycle_forest_recovered_tv r P key
    refine (halfMassL1_triangle P B (A P)).trans (add_le_add hB ?_)
    unfold B A nativeCycleForestRecoveredLaw applyFiniteRandomKernel
    apply (halfMassL1_mapLaw_contraction _ _ _).trans
    apply (halfMassL1_join _ _ _ _).trans
    rw [show halfMassL1 (mapLaw P key) (mapLaw P key)=0 from by simp [halfMassL1],zero_add]
    unfold nativeCycleConditionalTV pathMean
    apply sum_le_sum
    intro C _
    apply mul_le_mul_of_nonneg_left _ ((mapLaw P key).nonneg C)
    dsimp only
    have hh := map_comp_law (nativeFiniteKeyFibre P key C) (nativeMaskedForestRead r C)
      (nativeCycleForestJoin r C)
    change halfMassL1 (mapLaw (nativeFiniteKeyFibre P key C)
      (nativeCycleForestJoin r C ∘ nativeMaskedForestRead r C)) (K C)≤_
    rw [←hh]
    exact halfMassL1_mapLaw_contraction _ _ _
  have hA : halfMassL1 (A P) (A Q)≤halfMassL1 (mapLaw P key) (mapLaw Q key) := by
    unfold A applyFiniteRandomKernel
    apply (halfMassL1_mapLaw_contraction _ _ _).trans
    apply (halfMassL1_join _ _ _ _).trans
    simp [halfMassL1,pathMean]
  have hPQ := (halfMassL1_triangle P (A P) Q).trans
    (add_le_add (h P) ((halfMassL1_triangle (A P) (A Q) Q).trans
      (add_le_add hA ((native_half_l1_symm (A Q) Q).trans_le (h Q)))))
  exact hPQ.trans_eq (by ring)

set_option maxHeartbeats 2300000 in
theorem native_stopped_hole_debt_through_forest_reference
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W K n : ℕ) (d : V) (q : ℝ) (hq : 0<q) (hq' : q<1)
    (lengths : (j : ℕ)→Path (IntegerAction W×OrderedArrival W V) j→Finset ℕ)
    (cyc actual reference : (j : ℕ)→Path (IntegerAction W×OrderedArrival W V) j→ℝ)
    (hRows : ∀ j≤n,∀ w,0<(orderedTrueTape G W j T).mass w →
      firstLateEmpty K j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G W j T w
      let r := F.quota
      let P := nativeHostHoleLabelledLaw G F.state.unseen r F.valid d
      let Q := nativeERResidualLabelledLaw r q hq hq'
      let key := nativeLabelledCycleKey r (lengths j w)
      halfMassL1 (mapLaw P key) (mapLaw Q key)≤cyc j w ∧
      ∃ ref, nativeCycleConditionalTV r P key ref≤actual j w ∧
        nativeCycleConditionalTV r Q key ref≤reference j w) :
    nativeActualStopHoleTV G T W K n d q hq hq'≤
      nativeStoppedWeightedCost G T W K n (fun j w=>cyc j w+actual j w+reference j w) := by
  change nativeStoppedWeightedCost G T W K n _≤_
  apply native_stopped_weighted_cost_mono_on_pos
  intro j hj w hw hs
  have h := hRows j hj w hw hs
  dsimp only at h
  obtain ⟨hcyc,ref,hA,hB⟩ := h
  apply (native_cycle_forest_splice_through_reference _ _ _ _ ref).trans
  rw [native_labelled_cycle_key_bad_true_zero,native_labelled_cycle_key_bad_reference_zero,zero_add,zero_add]
  exact add_le_add (add_le_add hcyc hA) hB

#print axioms native_cycle_forest_splice_through_reference
#print axioms native_stopped_hole_debt_through_forest_reference
end
end JSP960.CriticalQuery.FixedSample

