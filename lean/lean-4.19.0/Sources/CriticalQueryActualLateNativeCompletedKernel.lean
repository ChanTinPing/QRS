module

public import CriticalQueryActualLateNativeTailKernel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

abbrev NativeVisibleClosedGraph (r : ℕ) :=
  Option (Fin (r+1)×Finset (Fin r×Fin r))

def nativeVisibleClosedGraph (W K n r : ℕ) (a : CriticalExactPrefixTape W n r) : NativeVisibleClosedGraph r :=
  (stoppedClosedGraphReadout W K n r a).map Prod.snd

def nativeFillClosedGraph (r : ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1) :
    NativeVisibleClosedGraph r→FiniteLaw (Finset (Fin r×Fin r))
  | none =>nativeGraphPointLaw ∅
  | some E=>applyFiniteRandomKernel (nativeERResidualLabelledLaw (r-E.1.val) q hq h1)
      (fun B=>uniformlyRelabelPairs (E.2∪putRemainingOrdinalPairs (Nat.le_of_lt_succ E.1.isLt) B))

theorem native_exact_prefix_completed_graph_contracts
    (W K T r : ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (A B : FiniteLaw (CriticalExactPrefixTape W T r)) (ε : ℝ)
    (h : EventTVBound A.mass B.mass ε) :
    let C := nativeFillClosedGraph r q hq h1 ∘ nativeVisibleClosedGraph W K T r
    EventTVBound (applyFiniteRandomKernel A C).mass (applyFiniteRandomKernel B C).mass ε := by
  dsimp only
  intro S
  exact (eventTV_of_halfMassL1 _ _ S).trans
    ((mass_l1_common_random_kernel_contracts _ _ _).trans (halfMassL1_le_of_EventTV _ _ ε h))

theorem native_visible_closed_graph_literal_stop
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r K n : ℕ) (d : V) (w : Path (IntegerAction W×OrderedArrival W V) n)
    (j : Fin (n+1)) (hStop : firstLateEmpty K n (mapPath Prod.fst n w)=some j.val) :
    let m := actualLateMaskMarkSet G W r 0 0 d
    let z := takeTape n j.val (Nat.le_of_lt_succ j.isLt) w
    nativeVisibleClosedGraph W K n r (chronologicalMarkedReadout m n [] w)=
      nativeVisibleClosedGraph W K j.val r (chronologicalMarkedReadout m j.val [] z) := by
  let m := actualLateMaskMarkSet G W r 0 0 d
  let z := takeTape n j.val (Nat.le_of_lt_succ j.isLt) w
  have hz : firstLateEmpty K j.val (mapPath Prod.fst j.val z)=some j.val :=
    (ordinal_first_late_empty_on_fine_prefix K n j.val (Nat.le_of_lt_succ j.isLt) w).mp hStop
  have h1 := true_visible_stopped_prefix_literal G W r K n d w j hStop
  have h2 := true_visible_stopped_prefix_literal G W r K j.val d z (Fin.last j.val) hz
  simp only [Fin.val_last,take_whole_tape] at h2
  dsimp only at h1 ⊢
  unfold nativeVisibleClosedGraph stoppedClosedGraphReadout
  rw [h1,h2]
  simp only [stoppedVisibleKnown,stoppedPrefixOrdinalPairs,Fin.val_last,z]
  split <;> simp_all

#print axioms native_exact_prefix_completed_graph_contracts
#print axioms native_visible_closed_graph_literal_stop
end
end JSP960.CriticalQuery.FixedSample
