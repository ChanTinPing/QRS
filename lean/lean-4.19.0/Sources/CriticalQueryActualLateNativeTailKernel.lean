module

public import CriticalQueryActualLateNativeStopWeights
public import CriticalQueryActualLateNativeRelabelSplice
public import CriticalQueryActualLateStoppedGraphAssembler
@[expose] public section

/-! Embed both late residue laws into the *same* final ordinal
coordinates, using the actual physical quota on one side and the
visible discovered size on the other. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
def nativeGraphPointLaw {A : Type*} [Fintype A] [DecidableEq A] (a : A) : FiniteLaw A :=
  mapLaw (nilLaw : FiniteLaw PUnit.{1}) (fun _=>a)

def nativeLateReferenceTailKernel (W n r : ℕ) (q : ℝ) (hq : 0<q) (hq' : q<1)
    (a : ExactLateStopTape W n r) : FiniteLaw (Finset (Fin r×Fin r)) :=
  let k := stoppedVisibleKnown W n r a
  if h : k≤r then mapLaw (nativeERResidualLabelledLaw (r-k) q hq hq') (putRemainingOrdinalPairs h)
  else nativeGraphPointLaw ∅

def nativeLatePhysicalHoleRow (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : CanonicalCursor V) (r k : ℕ) (d : V) : FiniteLaw (Finset (Fin r×Fin r)) :=
  if h : k≤r then
    if e : r-k=F.quota then
      mapLaw (nativeHostHoleLabelledLaw G F.state.unseen (r-k)
        (e.symm ▸ F.valid) d) (putRemainingOrdinalPairs h)
    else nativeGraphPointLaw ∅
  else nativeGraphPointLaw ∅

theorem actual_stop_time_native_tail_quota
    (G : SimpleGraph V) [DecidableRel G.Adj] (W r K j : ℕ)
    (hr : r≤(univ : Finset V).card) (hj : j≤r) (d : V)
    (hCap : ∀ x,(hostHits G x (univ : Finset V)).card≤W+2)
    (w : Path (IntegerAction W×OrderedArrival W V) j)
    (hw : 0<(orderedTrueTape G W j (initCanonical univ r hr)).mass w)
    (hStop : firstLateEmpty K j (mapPath Prod.fst j w)=some j) :
    let F := orderedForwardCursor G W j (initCanonical univ r hr) w
    let a := exactLateStopReadout W K j r
      (chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) j [] w)
    let k := stoppedVisibleKnown W j r a
    k≤r ∧ r-k=F.quota := by
  have hL := actual_stop_discovered_length_is_visible G W r K j hr hj d hCap w hw (Fin.last j) hStop
  dsimp only at hL
  change stoppedVisibleKnown W j r _= (chronologicalOrderedBirths (finalHistory j [] (takeTape j j le_rfl w))).length at hL
  rw [take_whole_tape] at hL
  have hQ := (true_visible_stop_exact_geometry G W r K j hr hj d hCap w hw hStop).2.2.2.2
  dsimp only at hQ ⊢
  rw [hL]
  omega

theorem native_tail_kernel_transport_half_l1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : CanonicalCursor V) (W n r : ℕ) (d : V)
    (a : ExactLateStopTape W n r) (q : ℝ) (hq : 0<q) (hq' : q<1)
    (hK : stoppedVisibleKnown W n r a≤r)
    (hQuota : r-stoppedVisibleKnown W n r a=F.quota) :
    halfMassL1 (nativeLatePhysicalHoleRow G F r (stoppedVisibleKnown W n r a) d)
      (nativeLateReferenceTailKernel W n r q hq hq' a)≤
    halfMassL1 (nativeHostHoleLabelledLaw G F.state.unseen (r-stoppedVisibleKnown W n r a)
      (hQuota.symm ▸ F.valid) d)
      (nativeERResidualLabelledLaw (r-stoppedVisibleKnown W n r a) q hq hq') := by
  unfold nativeLatePhysicalHoleRow nativeLateReferenceTailKernel
  simp only [dite_eq_left hK,dite_eq_left hQuota]
  exact halfMassL1_mapLaw_contraction _ _ _

/-- A directly usable probability budget for the single remaining
true-hole comparison. Its sum is an actual conditional loss at
the stopped fine tape, not a comparison on independent holes. -/
theorem native_late_true_tail_cost_at_stop
    (G : SimpleGraph V) [DecidableRel G.Adj] (W r K n : ℕ)
    (hr : r≤(univ : Finset V).card) (hn : n≤r) (d : V)
    (hCap : ∀ x,(hostHits G x (univ : Finset V)).card≤W+2)
    (q : ℝ) (hq : 0<q) (hq' : q<1) (E : ℝ) (hE : 0≤E)
    (hHole : ∀ j≤n,∀ w,0<(orderedTrueTape G W j (initCanonical univ r hr)).mass w →
      firstLateEmpty K j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G W j (initCanonical univ r hr) w
      halfMassL1 (nativeHostHoleLabelledLaw G F.state.unseen F.quota F.valid d)
        (nativeERResidualLabelledLaw F.quota q hq hq')≤E) :
    let T := initCanonical (univ : Finset V) r hr
    (∑ j∈range (n+1),pathMean (orderedTrueTape G W j T)
      (fun w=>if firstLateEmpty K j (mapPath Prod.fst j w)=some j then
        let F := orderedForwardCursor G W j T w
        let a := exactLateStopReadout W K j r
          (chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) j [] w)
        halfMassL1 (nativeLatePhysicalHoleRow G F r (stoppedVisibleKnown W j r a) d)
          (nativeLateReferenceTailKernel W j r q hq hq' a)
      else 0))≤E := by
  dsimp only
  apply native_stop_hole_average_bill G (initCanonical univ r hr) W K n hCap _ E hE
  intro j hj w hw hS
  obtain ⟨hK,hQuota⟩ := actual_stop_time_native_tail_quota G W r K j hr (hj.trans hn) d hCap w hw hS
  refine (native_tail_kernel_transport_half_l1 G _ W j r d _ q hq hq' hK hQuota).trans ?_
  have e := hHole j hj w hw hS
  dsimp only at e
  have hg (k : ℕ) (F : CanonicalCursor V) (e : k=F.quota) :
      halfMassL1 (nativeHostHoleLabelledLaw G F.state.unseen k (e.symm ▸ F.valid) d)
        (nativeERResidualLabelledLaw k q hq hq')=
      halfMassL1 (nativeHostHoleLabelledLaw G F.state.unseen F.quota F.valid d)
        (nativeERResidualLabelledLaw F.quota q hq hq') := by subst k; rfl
  exact (hg _ _ hQuota).trans_le e

#print axioms actual_stop_time_native_tail_quota
#print axioms native_late_true_tail_cost_at_stop
end
end JSP960.CriticalQuery.FixedSample
