module

public import CriticalQueryActualLateOrderedOrdinalRow
public import CriticalQueryActualLateOrderedJointPosterior
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ordered_ordinal_number_of_pops_bound {W : ℕ} (h : List (IntegerAction W)) :
    ordinalPopCount h≤h.length := by
  induction h with
  | nil => rfl
  | cons a h ih => cases a <;> simp only [ordinalPopCount,List.length_cons] <;> omega

omit [Fintype V] in
theorem literal_physical_action_is_good (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : ℕ} {C E : LiveState V} (A : AbstractOrdinalFIFO) (f : ℕ→V)
    (hQ : A.queue.map f=active C.queue)
    (hNorm : C.queue.current=[]→C.queue.next=[])
    {a : IntegerAction W} {z : OrderedArrival W V} (hStep : LiteralLatePhysicalStep G W C a z E) :
    ordinalCountActionGood A (W+2) a := by
  cases hStep with
  | restart x hc hx =>
    change A.queue=[]
    apply List.map_eq_nil_iff.mp ((hQ.trans (by simp [active,hc,hNorm hc])))
  | pop x xs m w hc hd =>
    refine ⟨?_,Nat.le_of_lt_succ m.isLt⟩
    intro hn
    rw [hn,List.map_nil] at hQ
    simp [active,hc] at hQ

def trueOrderedOrdinalInvariant (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W r : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) : Prop :=
  PairReplayLedger G T W d r (W+2) h ∧ physicalExactQuota G T W r h ∧
    ordinalQueueSuffix (ordinalFromCounts (h.map Prod.fst)) (ordinalPopCount (h.map Prod.fst)) ∧
    physicalProcessedOrdinals G T W h

theorem true_ordered_ordinal_initial (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r : ℕ) (hr : r≤(univ : Finset V).card) (d : V) :
    trueOrderedOrdinalInvariant G (initCanonical univ r hr) W r d [] := by
  refine ⟨pair_replay_initial_full_host G W d r (W+2) hr,?_,?_,?_⟩
  · simp [physicalExactQuota,ordinalFromCounts,orderedFineCursor,orderedCanonicalHistory,initCanonical]
  · simp [ordinalQueueSuffix,ordinalFromCounts,ordinalPopCount]
  · simp [physicalProcessedOrdinals,ordinalPopCount,orderedFineCursor,orderedCanonicalHistory,
      initCanonical,initialState,chronologicalOrderedBirths]

set_option maxHeartbeats 800000 in
theorem true_ordered_ordinal_step (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W r : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hInv : trueOrderedOrdinalInvariant G T W r d h)
    (hEarly : h.length<r)
    (hCap : ∀ x,(hostHits G x (orderedFineCursor G T W h).state.unseen).card≤W+2)
    (a : IntegerAction W×OrderedArrival W V) (ha : 0<(orderedTrueKernel G T W h).mass a) :
    LiteralLatePhysicalStep G W (orderedFineCursor G T W h).state a.1 a.2
      (orderedFineCursor G T W (a::h)).state ∧ trueOrderedOrdinalInvariant G T W r d (a::h) := by
  let C := orderedFineCursor G T W h
  let A := ordinalFromCounts (h.map Prod.fst)
  let p := ordinalPopCount (h.map Prod.fst)
  obtain ⟨hL,hExact,hSuf,hProc⟩:=hInv
  have hAl : A.queue.map (fun i=>(chronologicalOrderedBirths h).getD i d)=active C.state.queue:=hL.aligned.2
  have hNorm : C.state.queue.current=[]→C.state.queue.next=[]:=hL.live.2.2.2.2.2.2.2
  have hNE : C.state.queue.current≠[] ∨ 0<C.quota := by
    by_cases hQ : C.state.queue.current=[]
    · right
      have he := List.map_eq_nil_iff.mp (hAl.trans (by simp [active,hQ,hNorm hQ]))
      have hlen : A.known-p=0 := by
        have hh : A.queue=List.range' p (A.known-p) := hSuf.2
        rw [he] at hh
        simpa using congrArg List.length hh.symm
      have hp : p≤h.length := by
        simpa only [p,List.length_map] using ordered_ordinal_number_of_pops_bound (h.map Prod.fst)
      have hE : C.quota+A.known=r := hExact
      omega
    · exact Or.inl hQ
  obtain ⟨hFit,hStep,_⟩:=ordered_actual_ordinal_row G C W hCap hNE a ha
  have hGood := literal_physical_action_is_good G A _ hAl hNorm hStep
  have hz : 0<(orderedCursorUpdate G W (canonicalArrival C) a.1).mass a.2 := by
    let M := orderedActualCount G W (canonicalArrival C)
    change 0<M.mass a.1*(orderedCursorUpdate G W (canonicalArrival C) a.1).mass a.2 at ha
    exact pos_of_mul_pos_right ha (M.nonneg _)
  have hLate :
      ordinalQueueSuffix (ordinalFromCounts ((a::h).map Prod.fst)) (ordinalPopCount ((a::h).map Prod.fst)) := by
    cases a with
    | mk m z =>
      cases m with
      | none => exact actual_ordinal_queue_suffix_step A p (W+2) none hSuf hGood
      | some k => exact actual_ordinal_queue_suffix_step A p (W+2) (some k) hSuf hGood
  exact ⟨hStep,(positive_fixed_count_advances_replay_ledger G T W d 0 (Fintype.card V:ℝ) r (W+2) h
      a.1 a.2 hL hGood hFit hz).2,actual_physical_exact_quota_step G T W r 0 (Fintype.card V:ℝ)
      h a.1 a.2 hExact hFit hz,hLate,physical_processed_ordinals_positive_step G T W d 0
      (Fintype.card V:ℝ) r (W+2) h a.1 a.2 hL hSuf hProc hFit hz⟩

theorem true_ordered_ordinal_path (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W r n : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hInv : trueOrderedOrdinalInvariant G T W r d h) (hEarly : h.length+n≤r)
    (hCap : ∀ x,(hostHits G x (orderedFineCursor G T W h).state.unseen).card≤W+2)
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hw : 0<(pathLaw (orderedTrueKernel G T W) h n).mass w) :
    alongLateLift (trueOrderedOrdinalInvariant G T W r d) n h w ∧
      trueOrderedOrdinalInvariant G T W r d (finalHistory n h w) := by
  induction n generalizing h with
  | zero => exact ⟨trivial,hInv⟩
  | succ n ih =>
    let K := orderedTrueKernel G T W
    change 0<(K h).mass w.1*(pathLaw K (w.1::h) n).mass w.2 at hw
    have h1 := pos_of_mul_pos_left hw ((pathLaw K (w.1::h) n).nonneg _)
    have h2 := pos_of_mul_pos_right hw ((K h).nonneg _)
    obtain ⟨_,hI⟩:=true_ordered_ordinal_step G T W r d h hInv (by omega) hCap w.1 h1
    have hU := ordered_advance_unseen_subset G (orderedFineCursor G T W h) W w.1.2
    have hCN (x : V) : (hostHits G x (orderedFineCursor G T W (w.1::h)).state.unseen).card≤W+2 :=
      (card_le_card (filter_subset_filter _ hU)).trans (hCap _)
    have hL : (w.1::h).length+n≤r := by simp only [List.length_cons]; omega
    obtain ⟨hR,hF⟩:=ih (w.1::h) hI hL hCN w.2 h2
    exact ⟨⟨hInv,hR⟩,hF⟩

#print axioms true_ordered_ordinal_path
end
end JSP960.CriticalQuery.FixedSample
