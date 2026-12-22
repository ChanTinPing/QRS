module

public import CriticalQueryCanonicalEarlyLaw
public import CriticalQueryActualCohortTape
@[expose] public section

/-!
# The actual canonical observations determine the chronological cohort tape
In particular a batch uses the canonical list order, not arbitrary ordering
of its sampled positive set. Both clocks expose the same root gaps.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]

def canonicalStamp (T : CanonicalCursor V) (z : Arrival (V:=V)) : Option (V×List V) :=
  match T.state.queue.current,z with
  | x::_, some (.inl H) => some (x,H.toList)
  | _,_ => none

def canonicalCohortTrace (G : SimpleGraph V) [DecidableRel G.Adj] :
    CanonicalCursor V→List (Arrival (V:=V))→List (Option (V×List V))
  | _,[] => []
  | T,z::zs => canonicalStamp T z :: canonicalCohortTrace G (canonicalAdvance G T z) zs


/-- The preaction cursor at a chronological index of an answer list. -/
def canonicalAt (G : SimpleGraph V) [DecidableRel G.Adj] :
    CanonicalCursor V→List (Arrival (V:=V))→ℕ→CanonicalCursor V
  | T,_,0 => T
  | T,[],_+1 => T
  | T,z::zs,i+1 => canonicalAt G (canonicalAdvance G T z) zs i

def AlignedCursor (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (T : CanonicalCursor V) (ys : List (Observation V)) : Prop :=
  ∀ i<ys.length,
    let U := canonicalAt G T (ys.map fifoArrival) i
    let U' := canonicalAt G T (ys.map fifoArrival) (i+1)
    U.quota=(S∩U.state.unseen).card ∧ TrueBFSStep G S U.state (observedAt ys i) U'.state

theorem alignedCursor_cons (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (T : CanonicalCursor V) (o : Observation V) (ys : List (Observation V))
    (hq : T.quota=(S∩T.state.unseen).card)
    (hStep : TrueBFSStep G S T.state o (canonicalAdvance G T (fifoArrival o)).state)
    (hTail : AlignedCursor G S (canonicalAdvance G T (fifoArrival o)) ys) :
    AlignedCursor G S T (o::ys) := by
  intro i hi
  cases i with
  | zero => simpa only [List.map_cons,canonicalAt,observedAt,List.getElem?_cons_zero,Option.getD_some]
      using And.intro hq hStep
  | succ i => exact hTail i (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi)

theorem canonical_replay_recorded_annotated (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (T : CanonicalCursor V) (ys : List (Observation V))
    (hTrace : canonicalTrace G T ys) (hT : liveInvariant G S T.state)
    (hQ : T.quota=(S∩T.state.unseen).card)
    (hAtom : 0<eagerWeight (fun _=>(1:ℝ)) ys (S∩T.state.unseen)) :
    RecordedFIFO G S T.state ys (canonicalCohortTrace G T (ys.map fifoArrival))
      (finalCanonical G T ys).state ∧ AlignedCursor G S T ys := by
  induction ys generalizing T with
  | nil => exact ⟨.nil _,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | cons y ys ih =>
    cases y with
    | batch C H =>
      obtain ⟨x,old,hX,rfl⟩ := hTrace.1
      let B := hostHits G x T.state.unseen
      let T' := canonicalAdvance G T (some (.inl H))
      have hBU : B⊆T.state.unseen := filter_subset _ _
      have hEq : (S∩T.state.unseen)∩B=H := by
        by_contra! h
        simp only [eagerWeight,ite_eq_right (show (S∩T.state.unseen)∩hostHits G x T.state.unseen≠H
          from h)] at hAtom
        exact (lt_irrefl _ hAtom).elim
      have hD : children G x T.state.unseen S=H := by
        change S∩B=_
        rw [←hEq]
        ext v
        simp only [mem_inter]
        exact ⟨fun h=>⟨⟨h.1,hBU h.2⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
      have hN := canonical_observed_pop G S T hQ x old hX
      simp only [hD] at hN
      have hCap : H⊆B ∧ H.card≤T.quota ∧ T.quota-H.card≤(T.state.unseen\B).card := by
        refine ⟨?_,?_,?_⟩
        · rw [←hEq]; exact inter_subset_right
        · rw [hQ,←hEq]; exact card_le_card inter_subset_left
        · rw [hQ,←hEq]
          have hh := intersection_quota_batch S T.state.unseen B hBU
          have he : (S∩T.state.unseen)∩B=S∩B := by
            ext z; simp only [mem_inter]
            exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hBU h.2⟩,h.2⟩⟩
          rw [he,←hh]
          exact card_le_card inter_subset_right
      have hCap' : H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
          T.quota-H.card≤(T.state.unseen\hostHits G x T.state.unseen).card := hCap
      have hState : T'.state=actualPop G T.state x H.toList := by
        simp only [T',canonicalAdvance,hX,dite_eq_left hCap']
      have hNew : T'.state.unseen=T.state.unseen\B := by
        rw [hState]; rfl
      have hA' : 0<eagerWeight (fun _=>1) ys (S∩T'.state.unseen) := by
        rw [hNew]
        have he : S∩(T.state.unseen\B)=(S∩T.state.unseen)\B := by
          ext z; simp only [mem_sdiff,mem_inter]; tauto
        rw [he]
        simpa only [eagerWeight,ite_eq_left (show (S∩T.state.unseen)∩hostHits G x T.state.unseen=H from hEq)]
          using hAtom
      obtain ⟨hTail,hAligned⟩ := ih T' hTrace.2 (hN.2.1.invariant G S hT) hN.2.2 hA'
      have hTail' : RecordedFIFO G S (actualPop G T.state x H.toList) ys
          (canonicalCohortTrace G T' (ys.map fifoArrival)) (finalCanonical G T' ys).state := hState ▸ hTail
      refine ⟨?_,alignedCursor_cons _ _ _ _ _ hQ hN.2.1 hAligned⟩
      change RecordedFIFO G S T.state (.batch (hostHits G x T.state.unseen) H::ys)
        (canonicalStamp T (some (.inl H))::canonicalCohortTrace G T' (ys.map fifoArrival))
        (finalCanonical G T' ys).state
      simp only [canonicalStamp,hX]
      simpa only [toList_toFinset] using
        (RecordedFIFO.pop T.state (finalCanonical G T' ys).state x old hX H.toList H.nodup_toList
          ((toList_toFinset H).trans hD.symm) ys _ hTail')
    | restart x =>
      let T' := canonicalAdvance G T (some (.inr x))
      have hX : T.state.queue.current=[] := hTrace.1
      have hE : active T.state.queue=[] := by simp [active,hX,hT.2.2.2.2.2.2.2 hX]
      have hx : x∈S∩T.state.unseen := by
        by_cases h : x∈S∩T.state.unseen
        · exact h
        · simp only [eagerWeight,ite_eq_right h] at hAtom
          exact (lt_irrefl _ hAtom).elim
      have hN := canonical_observed_root G S T hT hQ x hx hE
      have hu := (mem_inter.mp hx).2
      have hOn : x∈T.state.unseen ∧ 0<T.quota ∧ T.quota-1≤(T.state.unseen.erase x).card := by
        refine ⟨hu,hQ ▸ card_pos.mpr ⟨x,hx⟩,?_⟩
        rw [hQ,←intersection_quota_restart S T.state.unseen x hx]
        exact card_le_card inter_subset_right
      have hState : T'.state=actualRestart T.state x := by
        simp only [T',canonicalAdvance,hX,dite_eq_left hOn]
      have hA' : 0<eagerWeight (fun _=>1) ys (S∩T'.state.unseen) := by
        rw [hState]
        change 0<eagerWeight (fun _=>1) ys (S∩T.state.unseen.erase x)
        have he : S∩T.state.unseen.erase x=(S∩T.state.unseen).erase x := by
          ext z; simp only [mem_erase,mem_inter]; tauto
        rw [he]
        simp only [eagerWeight,ite_eq_left hx] at hAtom
        exact pos_of_mul_pos_right hAtom (by positivity)
      obtain ⟨hTail,hAligned⟩ := ih T' hTrace.2 (hN.2.1.invariant G S hT) hN.2.2 hA'
      have hTail' : RecordedFIFO G S (actualRestart T.state x) ys
          (canonicalCohortTrace G T' (ys.map fifoArrival)) (finalCanonical G T' ys).state := hState ▸ hTail
      refine ⟨?_,alignedCursor_cons _ _ _ _ _ hQ hN.2.1 hAligned⟩
      simp only [List.map_cons,canonicalCohortTrace,canonicalStamp,hX,fifoArrival,finalCanonical]
      exact RecordedFIFO.restart T.state (finalCanonical G T' ys).state x hE hx
        (fun hD=>disjoint_left.mp hT.2.2.2.2.1 hD hu) ys _ hTail'


theorem canonical_replay_recorded (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (T : CanonicalCursor V) (ys : List (Observation V))
    (hTrace : canonicalTrace G T ys) (hT : liveInvariant G S T.state)
    (hQ : T.quota=(S∩T.state.unseen).card)
    (hAtom : 0<eagerWeight (fun _=>(1:ℝ)) ys (S∩T.state.unseen)) :
    RecordedFIFO G S T.state ys (canonicalCohortTrace G T (ys.map fifoArrival))
      (finalCanonical G T ys).state :=
  (canonical_replay_recorded_annotated G S T ys hTrace hT hQ hAtom).1

#print axioms canonical_replay_recorded_annotated

#print axioms canonical_replay_recorded

omit [DecidableEq V] in
theorem pathPayloads_length_at (n : ℕ) (tr : Path (Arrival (V:=V)) n) :
    (pathPayloads n tr).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pathPayloads,ih]

theorem canonicalCohortTrace_length (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (zs : List (Arrival (V:=V))) :
    (canonicalCohortTrace G T zs).length=zs.length := by
  induction zs generalizing T with
  | nil => rfl
  | cons z zs ih => simp [canonicalCohortTrace,ih]

theorem canonical_cohort_stamp_is_path_read (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (n : ℕ) (hs : List (Arrival (V:=V)))
    (tr : Path (Arrival (V:=V)) n) (i : Fin n) :
    (canonicalCohortTrace G (canonicalHistory G T hs) (pathPayloads n tr))[i.val]? =
      some (canonicalStamp (canonicalHistory G T (pathReadAt n hs tr i).1)
        (pathReadAt n hs tr i).2) := by
  induction n generalizing hs with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [pathPayloads,canonicalCohortTrace,pathReadAt]
    · simpa only [pathPayloads,canonicalCohortTrace,Fin.val_succ,List.getElem?_cons_succ,
        pathReadAt,Fin.cases_succ,canonicalHistory] using ih (tr.1::hs) tr.2 j

variable [Fintype V]

theorem actual_early_canonical_archived_tape_annotated (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (n : ℕ) (hn : n≤r)
    (tr : Path (Arrival (V:=V)) n)
    (hPos : 0<(canonicalPathLaw G (initCanonical P r hr) n []).mass tr) :
    let T := initCanonical P r hr
    let tape := canonicalCohortTrace G T (pathPayloads n tr)
    let F := (canonicalHistory G T (finalHistory n [] tr)).state
    tape.length=n ∧
      ∃ S∈P.powersetCard r,∃ obs : List (Observation V),
        obs.map fifoArrival=pathPayloads n tr ∧ AlignedCursor G S T obs ∧ RecordedFIFO G S (initialState P) obs tape F ∧
        ∃ C : CohortBook F.queue,componentBatches C=trailingPops [] tape := by
  dsimp only
  let T := initCanonical P r hr
  obtain ⟨obs,hAlign,hTrace,hFeas,_⟩ := early_canonical_unconditional_initial_path_atom G P r hr n hn tr hPos
  obtain ⟨S,hS,hA⟩ := feasible_has_eager_sample P r obs hFeas
  obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hS
  have hQ : T.quota=(S∩T.state.unseen).card := by
    change r=(S∩P).card
    rw [inter_eq_left.mpr hSub,hCard]
  have hP : 0<eagerWeight (fun _=>1) obs (S∩T.state.unseen) := by
    change 0<eagerWeight (fun _=>1) obs (S∩P)
    rwa [inter_eq_left.mpr hSub]
  obtain ⟨hRec,hAnno⟩ := canonical_replay_recorded_annotated G S T obs hTrace (initial_invariant G P S hSub) hQ hP
  rw [←hAlign,final_history_observation_alignment G T n [] tr obs hAlign]
  refine ⟨(canonicalCohortTrace_length G T _).trans ?_,S,hS,obs,rfl,hAnno,hRec,?_⟩
  · rw [hAlign,pathPayloads_length_at]
  · exact hRec.cohorts_follow_real_tape G S emptyCohortBook

theorem actual_early_canonical_archived_tape (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (n : ℕ) (hn : n≤r)
    (tr : Path (Arrival (V:=V)) n)
    (hPos : 0<(canonicalPathLaw G (initCanonical P r hr) n []).mass tr) :
    let T := initCanonical P r hr
    let tape := canonicalCohortTrace G T (pathPayloads n tr)
    let F := (canonicalHistory G T (finalHistory n [] tr)).state
    tape.length=n ∧
      ∃ S∈P.powersetCard r,∃ obs : List (Observation V),
        obs.map fifoArrival=pathPayloads n tr ∧ RecordedFIFO G S (initialState P) obs tape F ∧
        ∃ C : CohortBook F.queue,componentBatches C=trailingPops [] tape := by
  dsimp only
  obtain ⟨hLen,S,hS,obs,hSame,_,hRecord,C,hC⟩ :=
    actual_early_canonical_archived_tape_annotated G P r hr n hn tr hPos
  exact ⟨hLen,S,hS,obs,hSame,hRecord,C,hC⟩

#print axioms actual_early_canonical_archived_tape
#print axioms canonical_cohort_stamp_is_path_read

end
end JSP960.CriticalQuery.FixedSample
