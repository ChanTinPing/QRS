module

public import CriticalQueryActualLateNativeCyclicKey
public import CriticalQueryActualLateNativeForestDebt
@[expose] public section

/-! Production hole-debt split with a single common deterministic
cyclic key and zero graph reconstruction charge on both rows. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 2300000 in
theorem native_stopped_hole_debt_from_core_census
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W K n : ℕ) (d : V) (q : ℝ) (hq : 0<q) (hq' : q<1)
    (lengths : (j : ℕ)→Path (IntegerAction W×OrderedArrival W V) j→Finset ℕ)
    (cyc forst : (j : ℕ)→Path (IntegerAction W×OrderedArrival W V) j→ℝ)
    (hRows : ∀ j≤n,∀ w,0<(orderedTrueTape G W j T).mass w →
      firstLateEmpty K j (mapPath Prod.fst j w)=some j →
      let S := orderedForwardCursor G W j T w
      let r := S.quota
      let P := nativeHostHoleLabelledLaw G S.state.unseen r S.valid d
      let Q := nativeERResidualLabelledLaw r q hq hq'
      let key := nativeLabelledCycleKey r (lengths j w)
      halfMassL1 (mapLaw P key) (mapLaw Q key)≤cyc j w ∧
      ∃ f : NativeLabelledCycleBlock r→ℝ, pathMean (mapLaw P key) f≤forst j w ∧
      ∀ C,halfMassL1 (mapLaw (nativeFiniteKeyFibre P key C) (nativeMaskedForestRead r C))
        (mapLaw (nativeFiniteKeyFibre Q key C) (nativeMaskedForestRead r C))≤f C) :
    nativeActualStopHoleTV G T W K n d q hq hq'≤
      nativeStoppedWeightedCost G T W K n (fun j w=>cyc j w+forst j w) := by
  classical
  let key := fun j w=>nativeLabelledCycleKey (orderedForwardCursor G W j T w).quota (lengths j w)
  have h := native_stopped_hole_debt_from_labelled_forest_splice G T W K n d q hq hq'
    key key (fun _ _=>0) (fun _ _=>0) cyc forst ?_
  · simpa only [zero_add] using h
  · intro j hj w hw hS
    dsimp only
    exact ⟨(native_labelled_cycle_key_bad_true_zero G _ _ _ d _).le,
      (native_labelled_cycle_key_bad_reference_zero _ q hq hq' _).le,
      hRows j hj w hw hS⟩

#print axioms native_stopped_hole_debt_from_core_census
end
end JSP960.CriticalQuery.FixedSample

