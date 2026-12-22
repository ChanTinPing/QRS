module

public import CriticalQueryArchiveCanonicalPrefix
@[expose] public section

/-! Bounded genuine cohort archives from one fixed-size retained sample.
The short prefix is taken from the same realization; no different
eager completion or graph is selected to supply its batch cap. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem conditional_sample_positive_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (S : Finset V)
    (n m : ℕ) (hm : m≤n) (hs : List (Arrival (V:=V))) (tr : Path (Arrival (V:=V)) n)
    (h : 0<(conditionalSamplePathLaw G T S n hs).mass tr) :
    0<(conditionalSamplePathLaw G T S m hs).mass (takeTape n m hm tr) := by
  induction n generalizing m hs with
  | zero =>
    have he : m=0 := by omega
    subst m
    simp [takeTape,conditionalSamplePathLaw,pathLaw,nilLaw]
  | succ n ih =>
    cases m with
    | zero => simp [takeTape,conditionalSamplePathLaw,pathLaw,nilLaw]
    | succ m =>
      let p := sampleCursorKernel G S (canonicalHistory G T hs)
      let Q := conditionalSamplePathLaw G T S n (tr.1::hs)
      change 0 < p.mass tr.1*Q.mass tr.2 at h
      have h1 := pos_of_mul_pos_left h (Q.nonneg _)
      have h2 := pos_of_mul_pos_right h (p.nonneg _)
      have ht := ih m (Nat.le_of_succ_le_succ hm) (tr.1::hs) tr.2 h2
      change 0<p.mass tr.1*(conditionalSamplePathLaw G T S m (tr.1::hs)).mass _
      exact mul_pos h1 ht

theorem true_joint_prefix_positive (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (S : Finset V)
    (n m : ℕ) (hm : m≤n) (tr : Path (Arrival (V:=V)) n)
    (h : 0<(jointSampleCanonical G P r hr n).mass (S,tr)) :
    0<(jointSampleCanonical G P r hr m).mass (S,takeTape n m hm tr) := by
  let T := initCanonical P r hr
  let p := retainedSliceLaw P r hr
  let q := conditionalSamplePathLaw G T S n []
  change 0<p.mass S*q.mass tr at h
  have h1 := pos_of_mul_pos_left h (q.nonneg _)
  have h2 := pos_of_mul_pos_right h (p.nonneg _)
  exact mul_pos h1 (conditional_sample_positive_prefix G T S n m hm [] tr h2)

omit [Fintype V] in
theorem canonical_at_path_prefix_agrees (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (n m : ℕ) (hm : m≤n) (tr : Path (Arrival (V:=V)) n)
    (j : ℕ) (hj : j≤m) :
    canonicalAt G T (pathPayloads m (takeTape n m hm tr)) j = canonicalAt G T (pathPayloads n tr) j := by
  induction n generalizing m j T with
  | zero =>
    have hx : m=0 := by omega
    subst m
    rfl
  | succ n ih =>
    cases j with
    | zero => simp only [canonicalAt]
    | succ j =>
      cases m with
      | zero => omega
      | succ m =>
        simp only [takeTape,pathPayloads,canonicalAt]
        exact ih (canonicalAdvance G T tr.1) m (Nat.le_of_succ_le_succ hm) tr.2 j (Nat.le_of_succ_le_succ hj)

theorem true_same_sample_capped_book_at_preread
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (r : ℕ) (hr : r≤P.card)
    (K : ℕ) (hKr : K≤r) (S : Finset V) (tr : Path (Arrival (V:=V)) K)
    (hJ : 0<(jointSampleCanonical G P r hr K).mass (S,tr))
    (C : TrueChronology G P S K)
    (hAlign : ∀ j : Fin K,C.state j.val=(truePathCursor G (initCanonical P r hr) K tr j.val).state)
    (W M : ℕ) (hW : ∀ j≤K,(active (C.state j).queue).length≤W)
    (hM : ∀ x∈P,(hostHits G x S).card≤M) (i : Fin K) :
    let T := initCanonical P r hr
    let U := canonicalHistory G T (pathReadAt K [] tr i).1
    let t := canonicalCohortTrace G T (pathPayloads i.val (takeTape K i.val i.isLt.le tr))
    ∃ book : CohortBook U.state.queue, componentBatches book=trailingPops [] t ∧ ArchiveWidthCap book W ∧
      ∀ grp,(grp=book.scanned ∨ grp∈book.history)→∀ elt∈grp,elt.2.length≤M := by
  dsimp only
  let T := initCanonical P r hr
  let v := takeTape K i.val i.isLt.le tr
  let U := canonicalHistory G T (pathReadAt K [] tr i).1
  let t := canonicalCohortTrace G T (pathPayloads i.val v)
  obtain ⟨hSS,obs,hObs,hTrace,_,hAtom⟩ := joint_sample_positive_is_eager G P r hr i.val
    (i.isLt.le.trans hKr) S v (true_joint_prefix_positive G P r hr S K i.val i.isLt.le tr hJ)
  obtain ⟨hS,hSr⟩ := mem_powersetCard.mp hSS
  have hInv : liveInvariant G S T.state := initial_invariant G P S hS
  have hQ : T.quota=(S∩T.state.unseen).card := by
    change r=(S∩P).card
    rw [inter_eq_left.mpr hS,hSr]
  have hA : 0<eagerWeight (fun _=>1) obs (S∩T.state.unseen) := by
    change 0<eagerWeight (fun _=>1) obs (S∩P)
    rwa [inter_eq_left.mpr hS]
  have hRec := (canonical_replay_recorded_annotated G S T obs hTrace hInv hQ hA).1
  have hF := final_history_observation_alignment G T i.val [] v obs hObs
  rw [history_prefix_eq_preread K [] tr i] at hF
  change U=finalCanonical G T obs at hF
  rw [←hF,hObs] at hRec
  change RecordedFIFO G S (initialState P) obs t U.state at hRec
  have hW' : RecordedWidthGood (G:=G) (S:=S) (initialState P) U.state obs t W := by
    intro q ys zs a b hSplit hTape hPre _
    have hEx : canonicalCohortTrace G T ((ys++zs).map fifoArrival)=a++b := by
      rw [←hSplit,hObs]
      exact hTape
    have hq := hPre.canonical_prefix_state zs b T rfl hInv hQ hEx
    rw [←hSplit,hObs] at hq
    have hLen : obs.length=i.val := by rw [←List.length_map fifoArrival,hObs,pathPayloads_length_at]
    have hj : ys.length ≤ i.val := by rw [←hLen,hSplit,List.length_append]; omega
    rw [canonical_at_path_prefix_agrees G T K i.val i.isLt.le tr ys.length hj] at hq
    let j : Fin K := ⟨ys.length,hj.trans_lt i.isLt⟩
    have hC := hAlign j
    rw [truePathCursor,dite_eq_left j.isLt] at hC
    have he := canonical_cursor_is_path_read G T K [] tr j
    change canonicalAt G T (pathPayloads K tr) ys.length=canonicalHistory G T (pathReadAt K [] tr j).1 at he
    change C.state ys.length=(canonicalHistory G T (pathReadAt K [] tr j).1).state at hC
    rw [he,←hC] at hq
    rw [hq]
    exact hW j.val j.isLt.le
  obtain ⟨book,hBook,hCap⟩ := actual_capped_cohort_book hRec W hW'
  exact ⟨book,hBook,hCap,actual_cohort_batch_length_cap G P S hS M hM hRec book hBook⟩

#print axioms true_same_sample_capped_book_at_preread
end
end JSP960.CriticalQuery.FixedSample
