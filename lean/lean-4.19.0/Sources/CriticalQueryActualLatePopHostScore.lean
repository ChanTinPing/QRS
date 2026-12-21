module

public import CriticalQueryActualLatePhysicalInventory
public import CriticalQueryActualLiftedHostScoreMean
public import CriticalQueryActualOldLossAtPop
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def actualLatePopHostScore (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W : ℕ) (f : V→ℝ) (h : List (IntegerAction W×OrderedArrival W V)) : ℝ :=
  match (orderedFineCursor G T W h).state.queue.current with
  | [] => 0
  | x::_ => f x

theorem actual_late_row_PopHostScore_as_ordinal
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (f : V→ℝ) (n : ℕ)
    (h : List (IntegerAction W×OrderedArrival W V)) (w : Path (IntegerAction W×OrderedArrival W V) n)
    (a : IntegerAction W) (r e : ℝ)
    (hi : literalLatePhysicalInvariant G Wh T W d h)
    (hF : ordinalCountFeasible G (orderedFineCursor G T W h) a r e) :
    let L := chronologicalOrderedBirths (finalHistory n h w)
    actualLatePopHostScore G T W f h=
      (∑ i∈range (ordinalPopCount (a::h.map Prod.fst)),f (L.getD i d))-
        (∑ i∈range (ordinalPopCount (h.map Prod.fst)),f (L.getD i d)) := by
  dsimp only
  cases hNow : (orderedFineCursor G T W h).state.queue.current <;> cases a
  · simp [actualLatePopHostScore,hNow,ordinalPopCount]
  · simp only [ordinalCountFeasible,hNow] at hF
  · simp only [ordinalCountFeasible,hNow] at hF
  · rename_i x xs k
    obtain ⟨hx,he⟩:=physical_old_labels_at_parent G T W d h x xs hi.1.aligned hi.2.2.1 hNow
    obtain ⟨t,ht⟩:=chronological_births_prefix_of_replay n h w
    rw [ht]
    simp only [actualLatePopHostScore,hNow,ordinalPopCount,sum_range_succ,add_sub_cancel_left]
    have ht' : ((chronologicalOrderedBirths h)++t).getD (ordinalPopCount (h.map Prod.fst)) d =
        (chronologicalOrderedBirths h).getD (ordinalPopCount (h.map Prod.fst)) d := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hx,List.getD_eq_getElem?_getD]
    exact congrArg f (he.symm.trans ht'.symm)

theorem actual_late_pop_host_score_path_exact
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (f : V→ℝ)
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (n : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hi : literalLatePhysicalInvariant G Wh T W d h) (hK : h.length+n≤Wh.K)
    (hw : 0<(pathLaw (orderedLiftKernel G T W
      (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r))) h n).mass w) :
    let H := finalHistory n h w
    let R := chronologicalOrderedBirths H
    let u := actualLatePopHostScore G T W f
    costSum u H-costSum u h=
      (∑ i∈range (ordinalPopCount (H.map Prod.fst)),f (R.getD i d))-
        (∑ i∈range (ordinalPopCount (h.map Prod.fst)),f (R.getD i d)) := by
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let K := orderedLiftKernel G T W L
  induction n generalizing h with
  | zero => simp [finalHistory]
  | succ n ih =>
    have hLen : h.length<Wh.K := by omega
    change 0<(K h).mass w.1*(pathLaw K (w.1::h) n).mass w.2 at hw
    have hw1 := pos_of_mul_pos_left hw ((pathLaw K (w.1::h) n).nonneg _)
    have hw2 := pos_of_mul_pos_right hw ((K h).nonneg _)
    let M := orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h))
    change 0<(L (h.map Prod.fst)).mass w.1.1*(M w.1.1).mass w.1.2 at hw1
    have ha := pos_of_mul_pos_left hw1 ((M w.1.1).nonneg _)
    have hz := pos_of_mul_pos_right hw1 ((L (h.map Prod.fst)).nonneg _)
    have hA := literal_reference_support_good Wh.r Wh.cap p hp hp1 (h.map Prod.fst) w.1.1 ha
    have hF := pair_replay_ledger_forces_feasible G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B 0 h w.1.1
      hi.1 hA hLen Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh (fun _=>Nat.cast_nonneg _) Wh.hostSize
    have hi' := actual_literal_late_physical_invariant_step G Wh T W d p hp hp1 h w.1.1 w.1.2 hi hLen ha hz
    have hTail : (w.1::h).length+n≤Wh.K := by simp only [List.length_cons]; omega
    have hs := actual_late_row_PopHostScore_as_ordinal G Wh T W d f (n+1) h w w.1.1 0 _ hi hF
    have hh := ih (w.1::h) w.2 hi' hTail hw2
    dsimp only at hs hh ⊢
    simp only [costSum,List.map_cons,Prod.fst] at hh
    simp only [finalHistory] at hs ⊢
    linarith only [hs,hh]

theorem actual_late_supported_count_good
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W r C : ℕ)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (n : ℕ)
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hw : 0<(pathLaw (orderedLiftKernel G T W
      (cappedIntegerReference p hp hp1 C (literalReferenceRemaining r))) [] n).mass w) :
    ordinalCountScriptGood C n [] ((countLabelEquiv n).symm w).1 := by
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 C (literalReferenceRemaining r)
  let a := ((countLabelEquiv n).symm w).1
  let z := ((countLabelEquiv n).symm w).2
  have hZip : zipCountLabels n a z=w := (countLabelEquiv n).apply_symm_apply w
  rw [←hZip] at hw
  have hM := explicit_count_update_joint_atoms L
    (fun h=>orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h))) n [] a z
  change (pathLaw (orderedLiftKernel G T W L) [] n).mass (zipCountLabels n a z) =
    (pathLaw L [] n).mass a*(orderedFixedReferenceCounts G T W n [] a).mass z at hM
  change 0<(pathLaw (orderedLiftKernel G T W L) [] n).mass (zipCountLabels n a z) at hw
  rw [hM] at hw
  exact literal_reference_good_full_script r C p hp hp1 n [] a
    (pos_of_mul_pos_left hw ((orderedFixedReferenceCounts G T W n [] a).nonneg _))

theorem actual_late_total_pop_debt_le_host_score
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card) (f : V→ℝ) (hf : ∀ y,0≤f y)
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (n : ℕ) (w : Path (IntegerAction W×OrderedArrival W V) n) (hn : n≤Wh.K)
    (hw : 0<(pathLaw (orderedLiftKernel G (initCanonical univ Wh.r hr) W
      (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r))) [] n).mass w) :
    costSum (actualLatePopHostScore G (initCanonical univ Wh.r hr) W f) (finalHistory n [] w)≤
      liftedGoodHostScore f W n Wh.cap d w := by
  let T := initCanonical univ Wh.r hr
  let h := finalHistory n [] w
  let L := chronologicalOrderedBirths h
  let a := ((countLabelEquiv n).symm w).1
  have hi := actual_literal_late_initial_invariant G Wh W d hr
  have hLen : ([] : List (IntegerAction W×OrderedArrival W V)).length+n≤Wh.K := by simpa using hn
  have hA := (actual_literal_late_physical_invariant_on_support G Wh T W d p hp hp1 n [] w hi hLen hw).2
  have hG := actual_late_supported_count_good G T W Wh.r Wh.cap p hp hp1 n w hw
  have ht := actual_late_pop_host_score_path_exact G Wh T W d f p hp hp1 n [] w hi hLen hw
  dsimp only at ht
  simp only [costSum,List.map_nil,ordinalPopCount,range_zero,sum_empty,sub_zero] at ht
  have ha : h.map Prod.fst=finalHistory n [] a := actual_late_history_project Prod.fst n [] w
  have hSize := hA.2.2.1.1
  change ordinalPopCount (h.map Prod.fst)≤(ordinalFromCounts (h.map Prod.fst)).known at hSize
  rw [ha] at hSize
  rw [liftedGoodHostScore,if_pos hG,liftedActualHostScore]
  change costSum (actualLatePopHostScore G T W f) h≤
    ∑ i : Fin ((ordinalFromCounts (finalHistory n [] a)).known), f (L.getD i.val d)
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>f (L.getD i d)),ht,ha]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hSize) (fun i _ _=>hf _)

#print axioms actual_late_total_pop_debt_le_host_score
end
end JSP960.CriticalQuery.FixedSample
