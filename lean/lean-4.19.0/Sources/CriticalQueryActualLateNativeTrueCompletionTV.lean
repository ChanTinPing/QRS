module

public import CriticalQueryActualLateNativeTrueSpliceTVRow
public import CriticalQueryActualLateNativeStopDecomposition
@[expose] public section

/-! Interprets the true exact Marked FIFO prefix as an adjacency
measurement on the original retained sample. The only residual input
is a TV comparison of the concrete uniform finite hole law. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_true_joint_tape_mean (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W n : ℕ) (hCap : ∀ x,(hostHits G x T.state.unseen).card≤W+2)
    (f : Path (IntegerAction W×OrderedArrival W V) n→ℝ) :
    pathMean (orderedSampleJoint G T W n) (fun z=>f z.2)=pathMean (orderedTrueTape G W n T) f := by
  classical
  letI : DecidableEq (Path (IntegerAction W×OrderedArrival W V) n × Finset V) := Classical.decEq _
  have h := ordered_sample_joint_true_tape_and_residual G T W n hCap
  dsimp only at h
  have he := congrArg (fun P=>pathMean P (fun (z : Path (IntegerAction W×OrderedArrival W V) n×Finset V)=>f z.1)) h
  dsimp only at he
  rw [pathMean_mapLaw,pathMean_join_exact] at he
  simpa only [Function.comp_apply,finite_path_mean_const] using he

theorem native_graph_event_mean_mem_unit {A : Type*} [Fintype A] [DecidableEq A]
    (P : FiniteLaw A) (E : Finset A) :
    pathMean P (fun x=>if x∈E then 1 else 0)∈Set.Icc (0:ℝ) 1 := by
  classical
  rw [←native_graph_event_as_mean]
  refine ⟨sum_nonneg (fun x _=>P.nonneg x),?_⟩
  rw [←P.total]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun x _ _=>P.nonneg x)

theorem native_pathMean_stop_sub {Y : Type*} [Fintype Y] (R : FiniteLaw Y) (v u : Y→ℝ) (H : Y→Prop) [DecidablePred H] :
    pathMean R (fun y=>if H y then v y-u y else 0)=
      pathMean R (fun y=>if H y then v y else 0)-pathMean R (fun y=>if H y then u y else 0) := by
  unfold pathMean
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  by_cases h : H y <;> simp [h,mul_sub]

/-- Mean labelled comparison cost over the actual first-stopping
fine tape. Bad or unusual holes are charged by their genuine probability. -/
def nativeActualStopHoleTV (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W K n : ℕ) (d : V) (q : ℝ) (hq : 0<q) (h1 : q<1) : ℝ :=
  ∑ j∈range (n+1),pathMean (orderedTrueTape G W j T)
    (fun w=>if firstLateEmpty K j (mapPath Prod.fst j w)=some j then
      let F := orderedForwardCursor G W j T w
      halfMassL1 (nativeHostHoleLabelledLaw G F.state.unseen F.quota F.valid d)
        (nativeERResidualLabelledLaw F.quota q hq h1)
    else 0)

set_option maxHeartbeats 3200000 in
theorem native_true_labelled_adjacency_vs_completed_prefix_average
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (W r K n : ℕ) (hr : r≤(univ : Finset V).card) (hn : n≤r) (d : V)
    (hCap : ∀ x,(hostHits G x (univ : Finset V)).card≤W+2)
    (q : ℝ) (hq : 0<q) (h1 : q<1) (ε : ℝ) (_hε : 0≤ε)
    (hHole : nativeActualStopHoleTV G (initCanonical univ r hr) W K n d q hq h1≤ε) :
    let T := initCanonical (univ : Finset V) r hr
    let m := chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) n []
    let P := mapLaw (orderedTrueTape G W n T) m
    let C := nativeFillClosedGraph r q hq h1 ∘ nativeVisibleClosedGraph W K n r
    EventTVBound (nativeHostHoleLabelledLaw G univ r hr d).mass
      (applyFiniteRandomKernel P C).mass (probability P (fun a=>firstLateEmpty K n a.1=none)+ε) := by
  classical
  dsimp only
  let T := initCanonical (univ : Finset V) r hr
  let J := orderedSampleJoint G T W n
  let X := Finset V×Path (IntegerAction W×OrderedArrival W V) n
  let m := actualLateMaskMarkSet G W r 0 0 d
  let O := fun (z : X)=>firstLateEmpty K n (mapPath Prod.fst n z.2)
  let P := mapLaw (orderedTrueTape G W n T) (chronologicalMarkedReadout m n [])
  let C := nativeFillClosedGraph r q hq h1 ∘ nativeVisibleClosedGraph W K n r
  intro EV
  let f := fun B=>if B∈EV then (1:ℝ) else 0
  let a (S : Finset V) := pathMean (uniformlyRelabelPairs (nativeOrdinalSamplePairs G r d S)) f
  let b (w : Path (IntegerAction W×OrderedArrival W V) n) :=
    pathMean (C (chronologicalMarkedReadout m n [] w)) f
  let δ (z : X) := a z.1-b z.2
  have hA : pathMean (nativeHostHoleLabelledLaw G univ r hr d) f=pathMean J (fun z=>a z.1) := by
    unfold nativeHostHoleLabelledLaw nativeHostHoleOrdinalLaw
    rw [native_roll_closed_hole_mean,pathMean_mapLaw]
    unfold J orderedSampleJoint
    rw [pathMean_join_exact]
    simp only [finite_path_mean_const,Function.comp_apply]
    rfl
  have hB : pathMean (applyFiniteRandomKernel P C) f=pathMean J (fun z=>b z.2) := by
    rw [native_roll_closed_hole_mean]
    unfold P
    rw [pathMean_mapLaw,native_true_joint_tape_mean G T W n hCap b]
    rfl
  have hAB : pathMean (nativeHostHoleLabelledLaw G univ r hr d) f-
      pathMean (applyFiniteRandomKernel P C) f=pathMean J δ := by
    rw [hA,hB]
    unfold pathMean δ
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    ring
  have hO (x : X) (j : ℕ) (h : O x=some j) : j≤n := by
    have hJ := ((first_late_empty_exact K n (mapPath Prod.fst n x.2)).2 j h).1
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hJ).1)
  let bound (j : ℕ) := pathMean (orderedTrueTape G W j T)
    (fun w=>if firstLateEmpty K j (mapPath Prod.fst j w)=some j then
      let F := orderedForwardCursor G W j T w
      halfMassL1 (nativeHostHoleLabelledLaw G F.state.unseen F.quota F.valid d)
        (nativeERResidualLabelledLaw F.quota q hq h1) else 0)
  have hRows (j : ℕ) (hj : j≤n) : |pathMean J (fun x=>if O x=some j then δ x else 0)|≤bound j := by
    let j' : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    let a' (w : Path (IntegerAction W×OrderedArrival W V) j) :=
      let F := orderedForwardCursor G W j T w
      pathMean (retainedSliceLaw F.state.unseen F.quota F.valid)
        (fun S=>pathMean (nativeActualClosedHoleGraphRead G W r K j d w S) f)
    let b' (w : Path (IntegerAction W×OrderedArrival W V) j) :=
      pathMean (nativeFillClosedGraph r q hq h1
        (nativeVisibleClosedGraph W K j r (chronologicalMarkedReadout m j [] w))) f
    have ha := native_true_first_empty_physical_splice_mean G hTF W r K n j hr hn hj d hCap f
    have hb := ordered_sample_first_late_empty_residual G T W K n j hj hCap (fun w _=>b' w)
    dsimp only at hb
    simp only [finite_path_mean_const] at hb
    have hbOb (x : X) :
        (if O x=some j then b x.2 else 0)=(if O x=some j then b' (takeTape n j hj x.2) else 0) := by
      by_cases h : O x=some j
      · simp only [h,if_true]
        unfold b b' C
        have e := native_visible_closed_graph_literal_stop G W r K n d x.2 j' h
        dsimp only at e
        simp only [Function.comp_apply]
        rw [e]
      · simp [h]
    have hb' : pathMean J (fun x=>if O x=some j then b x.2 else 0)=
        pathMean (orderedTrueTape G W j T) (fun w=>if firstLateEmpty K j (mapPath Prod.fst j w)=some j then b' w else 0) := by
      rw [show (fun x=>if O x=some j then b x.2 else 0)=
        (fun x=>if O x=some j then b' (takeTape n j hj x.2) else 0) from funext hbOb]
      exact hb
    change |pathMean J (fun x=>if O x=some j then a x.1-b x.2 else 0)|≤_
    rw [native_pathMean_stop_sub J (fun x : X=>a x.1) (fun x : X=>b x.2) (fun x=>O x=some j)]
    have hAcut : pathMean J (fun x=>if O x=some j then a x.1 else 0)=
        pathMean (orderedTrueTape G W j T) (fun w=>if firstLateEmpty K j (mapPath Prod.fst j w)=some j then a' w else 0) := ha
    rw [hAcut,hb',←native_pathMean_stop_sub (orderedTrueTape G W j T) a' b' (fun x=>firstLateEmpty K j (mapPath Prod.fst j x)=some j)]
    unfold bound
    apply native_path_mean_abs_bound_by_cost
    intro w hw
    by_cases h : firstLateEmpty K j (mapPath Prod.fst j w)=some j
    · simp only [h,if_true]
      exact native_true_splice_row_event_diff G W r K j hr (hj.trans hn) d hCap w hw h q hq h1 EV
    · simp [h]
  have hBudget := native_partition_total_variation_charge J O n hO δ bound
    (fun x _ _=>by
      have hx := native_graph_event_mean_mem_unit (uniformlyRelabelPairs (nativeOrdinalSamplePairs G r d x.1)) EV
      have hy := native_graph_event_mean_mem_unit (C (chronologicalMarkedReadout m n [] x.2)) EV
      change a x.1∈Set.Icc (0:ℝ) 1 at hx
      change b x.2∈Set.Icc (0:ℝ) 1 at hy
      exact abs_le.mpr ⟨by unfold δ; linarith only [hx.1,hy.2],by unfold δ; linarith only [hx.2,hy.1]⟩) hRows
  have hE : ∑ j∈range (n+1),bound j≤ε := hHole
  have hMiss : probability J (fun x=>O x=none)=probability P (fun a=>firstLateEmpty K n a.1=none) := by
    rw [probability_eq_pathMean_indicator,probability_eq_pathMean_indicator]
    unfold P
    rw [pathMean_mapLaw]
    let miss := fun (w : Path (IntegerAction W×OrderedArrival W V) n)=>
      if firstLateEmpty K n (mapPath Prod.fst n w)=none then (1:ℝ) else 0
    calc
      _ = pathMean J (fun x=>miss x.2) := by
        apply congrArg (pathMean J)
        funext x
        unfold O miss
        split <;> simp_all
      _ = pathMean (orderedTrueTape G W n T) miss := native_true_joint_tape_mean G T W n hCap miss
      _ = _ := by
        apply congrArg (pathMean (orderedTrueTape G W n T))
        funext w
        simp only [miss,Function.comp_apply,chronological_marked_readout_count_projection]

  change |(∑ B∈EV,(nativeHostHoleLabelledLaw G univ r hr d).mass B)-
      (∑ B∈EV,(applyFiniteRandomKernel P C).mass B)|≤_
  rw [native_graph_event_as_mean,native_graph_event_as_mean,hAB]
  exact hBudget.trans (add_le_add hMiss.le hE)


theorem native_true_labelled_adjacency_vs_completed_prefix
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (W r K n : ℕ) (hr : r≤(univ : Finset V).card) (hn : n≤r) (d : V)
    (hCap : ∀ x,(hostHits G x (univ : Finset V)).card≤W+2)
    (q : ℝ) (hq : 0<q) (h1 : q<1) (ε : ℝ) (hε : 0≤ε)
    (hHole : ∀ j≤n,∀ w,0<(orderedTrueTape G W j (initCanonical univ r hr)).mass w →
      firstLateEmpty K j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G W j (initCanonical univ r hr) w
      halfMassL1 (nativeHostHoleLabelledLaw G F.state.unseen F.quota F.valid d)
        (nativeERResidualLabelledLaw F.quota q hq h1)≤ε) :
    let T := initCanonical (univ : Finset V) r hr
    let m := chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) n []
    let P := mapLaw (orderedTrueTape G W n T) m
    let C := nativeFillClosedGraph r q hq h1 ∘ nativeVisibleClosedGraph W K n r
    EventTVBound (nativeHostHoleLabelledLaw G univ r hr d).mass
      (applyFiniteRandomKernel P C).mass (probability P (fun a=>firstLateEmpty K n a.1=none)+ε) := by
  apply native_true_labelled_adjacency_vs_completed_prefix_average G hTF W r K n hr hn d hCap q hq h1 ε hε
  exact native_stop_hole_average_bill G (initCanonical univ r hr) W K n hCap _ ε hε hHole

#print axioms native_true_labelled_adjacency_vs_completed_prefix_average

end
end JSP960.CriticalQuery.FixedSample
