module

public import CriticalQueryActualLateNativeForestSplice
public import CriticalQueryActualLateNativeMixtureKernels
@[expose] public section

/-! Literal average passed to the production stopped-hole debt.
The two forest kernels are indexed by the actual leftover quota and the
same labelled frozen positions; no extra supremum over occupied tapes
is taken. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeStoppedWeightedCost (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W K n : ℕ)
    (c : (j : ℕ)→Path (IntegerAction W×OrderedArrival W V) j→ℝ) : ℝ :=
  ∑ j∈range (n+1),pathMean (orderedTrueTape G W j T)
    (fun w=>if firstLateEmpty K j (mapPath Prod.fst j w)=some j then c j w else 0)

theorem native_stopped_weighted_cost_mono_on_pos
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W K n : ℕ)
    (c C : (j : ℕ)→Path (IntegerAction W×OrderedArrival W V) j→ℝ)
    (h : ∀ j≤n,∀ w,0<(orderedTrueTape G W j T).mass w →
      firstLateEmpty K j (mapPath Prod.fst j w)=some j → c j w≤C j w) :
    nativeStoppedWeightedCost G T W K n c≤nativeStoppedWeightedCost G T W K n C := by
  classical
  unfold nativeStoppedWeightedCost pathMean
  apply sum_le_sum
  intro j hj
  apply sum_le_sum
  intro w _
  dsimp only
  by_cases hS : firstLateEmpty K j (mapPath Prod.fst j w)=some j
  · rw [ite_eq_left hS,ite_eq_left hS]
    by_cases hM : 0<(orderedTrueTape G W j T).mass w
    · exact mul_le_mul_of_nonneg_left (h j (Nat.le_of_lt_succ (mem_range.mp hj)) w hM hS) hM.le
    · rw [le_antisymm (le_of_not_gt hM) ((orderedTrueTape G W j T).nonneg w),zero_mul,zero_mul]
  · rw [ite_eq_right hS,ite_eq_right hS]

set_option maxHeartbeats 2700000 in
theorem native_stopped_hole_debt_from_labelled_forest_splice
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W K n : ℕ) (d : V) (q : ℝ) (hq : 0<q) (hq' : q<1)
    (keyP keyQ :
      (j : ℕ)→(w : Path (IntegerAction W×OrderedArrival W V) j)→
      let r := (orderedForwardCursor G W j T w).quota
      Finset (Fin r×Fin r)→NativeLabelledCycleBlock r)
    (a b cyc forst : (j : ℕ)→Path (IntegerAction W×OrderedArrival W V) j→ℝ)
    (hRows : ∀ j≤n,∀ w,0<(orderedTrueTape G W j T).mass w →
      firstLateEmpty K j (mapPath Prod.fst j w)=some j →
      let S := orderedForwardCursor G W j T w
      let r := S.quota
      let P := nativeHostHoleLabelledLaw G S.state.unseen r S.valid d
      let Q := nativeERResidualLabelledLaw r q hq hq'
      eventProb P (fun E=>¬NativeCycleBlockClosed r (keyP j w E) E)≤a j w ∧
      eventProb Q (fun E=>¬NativeCycleBlockClosed r (keyQ j w E) E)≤b j w ∧
      halfMassL1 (mapLaw P (keyP j w)) (mapLaw Q (keyQ j w))≤cyc j w ∧
      ∃ f : NativeLabelledCycleBlock r→ℝ, pathMean (mapLaw P (keyP j w)) f≤forst j w ∧
      ∀ C,halfMassL1 (mapLaw (nativeFiniteKeyFibre P (keyP j w) C) (nativeMaskedForestRead r C))
        (mapLaw (nativeFiniteKeyFibre Q (keyQ j w) C) (nativeMaskedForestRead r C))≤f C) :
    nativeActualStopHoleTV G T W K n d q hq hq'≤
      nativeStoppedWeightedCost G T W K n (fun j w=>a j w+b j w+cyc j w+forst j w) := by
  change nativeStoppedWeightedCost G T W K n _≤_
  apply native_stopped_weighted_cost_mono_on_pos
  intro j hj w hw hStop
  have h := hRows j hj w hw hStop
  dsimp only at h
  obtain ⟨hP,hQ,hC,f,hMean,hForest⟩ := h
  refine (native_labelled_cycle_forest_splice_bound _ _ _ _ _ f hForest).trans ?_
  exact add_le_add (add_le_add (add_le_add hP hQ) hC) hMean

#print axioms native_stopped_hole_debt_from_labelled_forest_splice
end
end JSP960.CriticalQuery.FixedSample

