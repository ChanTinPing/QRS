module

public import CriticalQueryActualLateNativePhysicalGraphAtStop
public import CriticalQueryActualLateNativeCompletedKernel
@[expose] public section

/-! Exact stopped mean of the original, uniformly selected induced
host graph. No redraw of the already exposed part enters this law. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeActualClosedHoleGraphRead (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r K j : ℕ) (d : V) (w : Path (IntegerAction W×OrderedArrival W V) j)
    (S : Finset V) : FiniteLaw (Finset (Fin r×Fin r)) :=
  let a := exactLateStopReadout W K j r
    (chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) j [] w)
  let k := stoppedVisibleKnown W j r a
  if h : k≤r then uniformlyRelabelPairs (assembleStoppedOrdinalPairs W j r
    (a,putRemainingOrdinalPairs h (nativeOrdinalSamplePairs G (r-k) d S)))
  else nativeGraphPointLaw ∅

set_option maxHeartbeats 2400000 in
theorem native_true_first_empty_physical_splice_mean
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (W r K n j : ℕ) (hr : r≤(univ : Finset V).card) (hn : n≤r) (hj : j≤n) (d : V)
    (hCap : ∀ x,(hostHits G x (univ : Finset V)).card≤W+2)
    (f : Finset (Fin r×Fin r)→ℝ) :
    let T := initCanonical (univ : Finset V) r hr
    pathMean (orderedSampleJoint G T W n) (fun z=>
      if firstLateEmpty K n (mapPath Prod.fst n z.2)=some j then
        pathMean (uniformlyRelabelPairs (nativeOrdinalSamplePairs G r d z.1)) f
      else 0)=
    pathMean (orderedTrueTape G W j T) (fun w=>
      let F := orderedForwardCursor G W j T w
      if firstLateEmpty K j (mapPath Prod.fst j w)=some j then
        pathMean (retainedSliceLaw F.state.unseen F.quota F.valid)
          (fun S=>pathMean (nativeActualClosedHoleGraphRead G W r K j d w S) f)
      else 0) := by
  classical
  dsimp only
  let T := initCanonical (univ : Finset V) r hr
  let P := orderedSampleJoint G T W n
  let F := orderedForwardCursor G W j T
  let g (w : Path (IntegerAction W×OrderedArrival W V) j) (S : Finset V) :=
    pathMean (nativeActualClosedHoleGraphRead G W r K j d w S) f
  have ht := ordered_sample_first_late_empty_residual G T W K n j hj hCap g
  dsimp only at ht
  rw [←ht]
  unfold pathMean
  apply sum_congr rfl
  rintro ⟨S,w⟩ _
  by_cases hP : 0<P.mass (S,w)
  · have hSample : 0<(retainedSliceLaw univ r hr).mass S*(orderedSampleTape G W S n T).mass w := hP
    have hS0 := pos_of_mul_pos_left hSample ((orderedSampleTape G W S n T).nonneg w)
    have hS : S∈(univ : Finset V).powersetCard r := by
      by_contra he
      have h0 : (retainedSliceLaw univ r hr).mass S=0 := by unfold retainedSliceLaw; exact ite_eq_right he
      linarith
    have hw : 0<(orderedSampleTape G W S n T).mass w :=
      pos_of_mul_pos_right hSample ((retainedSliceLaw univ r hr).nonneg S)
    let z := takeTape n j hj w
    have hz : 0<(orderedSampleTape G W S j T).mass z := by
      have hh := ordered_take_sample_tape_law G W S T n j hj
      rw [←hh]
      unfold mapLaw pushMass
      refine hw.trans_le ?_
      let : DecidableEq (Path (IntegerAction W×OrderedArrival W V) j) := Classical.decEq _
      have hNon (v : Path (IntegerAction W×OrderedArrival W V) n) (_ : v∈univ) :
          0≤(if takeTape n j hj v=z then (orderedSampleTape G W S n T).mass v else 0) := by
        split
        · exact (orderedSampleTape G W S n T).nonneg _
        · rfl
      have hsum := single_le_sum hNon (mem_univ w)
      rw [ite_eq_left (show takeTape n j hj w=z from rfl)] at hsum
      exact hsum
    by_cases h : firstLateEmpty K n (mapPath Prod.fst n w)=some j
    · have hStop := (ordinal_first_late_empty_on_fine_prefix K n j hj w).mp h
      obtain ⟨hK,hGraph⟩ := native_true_labelled_adjacency_at_stop G hTF W r K j hr (hj.trans hn) d hCap S hS z hz hStop
      change P.mass (S,w)*(if firstLateEmpty K n (mapPath Prod.fst n w)=some j then
        pathMean (uniformlyRelabelPairs (nativeOrdinalSamplePairs G r d S)) f else 0)=
        P.mass (S,w)*(if firstLateEmpty K n (mapPath Prod.fst n w)=some j then g z (S∩(F z).state.unseen) else 0)
      simp only [h,ite_true]
      unfold g nativeActualClosedHoleGraphRead
      rw [dite_eq_left hK,←hGraph]
    · simp only [h,ite_false,mul_zero]
  · have he : P.mass (S,w)=0 := le_antisymm (not_lt.mp hP) (P.nonneg _)
    change P.mass (S,w)*_=P.mass (S,w)*_
    rw [he,zero_mul,zero_mul]

#print axioms native_true_first_empty_physical_splice_mean
end
end JSP960.CriticalQuery.FixedSample
