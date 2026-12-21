module

public import RemovalTerminalLawEarlyTrackingBFLIntervals
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

def olderLadderPred (w : List LadderLetter) (v : ℕ) : ℕ :=
  ((ladderRun emptyLadder (w.take (v-1))).bind LadderState.other).getD 0

theorem ladderStep_last_predecessors (s t : LadderState) (c : LadderLetter)
    (hs : LadderGood s) (h : ladderStep s c=some t) :
    ∀ x, (x,t.last)∈t.edges ↔ x=t.last-1 ∨ x∈t.other := by
  have ha (v : Option ℕ) :
      ∀ x, (x,(ladderAppend s v).last)∈(ladderAppend s v).edges ↔
        x=(ladderAppend s v).last-1 ∨ x∈(ladderAppend s v).other := by
    intro x
    simpa [ladderAppend] using ladderAppend_incoming_exact s v hs x
  cases c with
  | escape =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    exact ha none
  | one =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    exact ha (some (s.last-1))
  | zero =>
    simp only [ladderStep] at h
    split at h
    · cases hs' : s.other with
      | none => simp [hs'] at h
      | some x =>
        rw [hs'] at h
        change some (ladderAppend s (some x))=some t at h
        simp only [Option.some.injEq] at h
        subst t
        exact ha (some x)
    · simp at h

theorem ladderRun_last_predecessors (w : List LadderLetter) (s : LadderState)
    (h : ladderRun emptyLadder w=some s) (hne : w≠[]) :
    ∀ x, (x,s.last)∈s.edges ↔ x=s.last-1 ∨ x∈s.other := by
  let c := w.getLast hne
  have hsplit : w.dropLast++[c]=w := List.dropLast_append_getLast hne
  rw [←hsplit,ladderRun_append] at h
  cases ht : ladderRun emptyLadder w.dropLast with
  | none => simp [ht] at h
  | some t =>
    have hstep : ladderStep t c=some s := by
      cases hp : ladderStep t c with
      | none => simp [ht,ladderRun,hp] at h
      | some u => simpa [ht,ladderRun,hp] using h
    have h0 : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
    exact ladderStep_last_predecessors t s c (ladderRun_good_count _ _ _ h0 ht).1 hstep

theorem bfl_noescape_prefix_pred (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (hB : BFLBoundedWord M w) (hno : .escape∉w) (v : ℕ) (hv : 2≤v)
    (hw : v≤w.length+1) :
    ∃ s, ladderRun emptyLadder (w.take (v-1))=some s ∧ s.last=v ∧
      s.other=some (olderLadderPred w v) ∧
      olderLadderPred w v+2≤v ∧ v≤olderLadderPred w v+M := by
  let p := w.take (v-1)
  have hpappend : p++w.drop (v-1)=w := List.take_append_drop _ _
  have hpB := BFLBoundedWord_prefix M hM p (w.drop (v-1)) (hpappend.symm ▸ hB)
  have hpno : .escape∉p := by
    intro hh
    apply hno
    rw [←hpappend]
    exact List.mem_append_left _ hh
  have hplen : p.length=v-1 := by
    dsimp [p]
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have hpne : p≠[] := by intro h; simp [h] at hplen; omega
  obtain ⟨s,hs⟩ := ladderWordAllowed_constructor p hpB.1
  obtain ⟨u,z,_,hoth,hlast⟩ := ladder_noescape_tail p s hs hpne hpno
  have hlast' := (ladder_count_exponents s p hs).1
  have hsval : s.last=v := by omega
  have hz : olderLadderPred w v=u.length := by
    unfold olderLadderPred
    change ((ladderRun emptyLadder p).bind LadderState.other).getD 0 = _
    rw [hs]
    simp [hoth]
  refine ⟨s,hs,hsval,by rw [hz,hoth],by rw [hz]; omega,?_⟩
  rw [hz,←hsval]
  exact bfl_noescape_older_predecessor_span M hM p s hs hpB hpno _ (by simp [hoth])

/-- Every numbered step of a no-escape BFL ladder retains the chain
predecessor and the canonical older predecessor computed from its prefix. -/
theorem bfl_noescape_real_incoming (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (h : ladderRun emptyLadder w=some t) (hB : BFLBoundedWord M w)
    (hno : .escape∉w) (v : ℕ) (hv : 2≤v) (hw : v≤t.last) :
    ∀ x,(x,v)∈t.edges ↔ x=v-1 ∨ x=olderLadderPred w v := by
  have ht := (ladder_count_exponents t w h).1
  obtain ⟨s,hs,hsv,ho,_,_⟩ := bfl_noescape_prefix_pred M hM w hB hno v hv (by omega)
  let p := w.take (v-1)
  have hsplit : p++w.drop (v-1)=w := List.take_append_drop _ _
  have hpne : p≠[] := by
    suffices H : 0<p.length by intro hh; simp [hh] at H
    dsimp [p]
    rw [List.length_take]
    omega
  have htail : ladderRun s (w.drop (v-1))=some t := by
    rw [←hsplit,ladderRun_append,hs] at h
    exact h
  have hs0 : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  have hsg := (ladderRun_good_count _ _ _ hs0 hs).1
  intro x
  have he : (x,v)∈t.edges ↔ (x,v)∈s.edges :=
    ⟨fun hx => ladderRun_only_new_larger_endpoint s t _ hsg htail _ hx hsv.ge,
      fun hx => ladderRun_edges_mono s t _ htail hx⟩
  rw [he,←hsv,ladderRun_last_predecessors p s hs hpne,ho]
  simp [hsv,eq_comm]


/-- The older predecessor stays put on zero and resets to the last
chain predecessor on one. This tracks b and b+1 in the gap proof. -/
theorem bfl_noescape_pred_consecutive (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (hB : BFLBoundedWord M w) (hno : .escape∉w) (v : ℕ) (hv : 2≤v)
    (hw : v≤w.length) :
    olderLadderPred w (v+1)=olderLadderPred w v ∨
    olderLadderPred w (v+1)=v-1 := by
  obtain ⟨s,hs,hsv,ho,_,_⟩ := bfl_noescape_prefix_pred M hM w hB hno v hv (by omega)
  obtain ⟨t,ht,htv,htoh,_,_⟩ := bfl_noescape_prefix_pred M hM w hB hno (v+1) (by omega) (by omega)
  have hi : v-1<w.length := by omega
  let c := w[v-1]
  have hcat : w.take ((v+1)-1) = (w.take (v-1))++[c] := by
    rw [show (v+1)-1=(v-1)+1 by omega,List.take_succ_eq_append_getElem hi]
  rw [hcat,ladderRun_append,hs] at ht
  have hstep : ladderStep s c=some t := by
    cases he : ladderStep s c with
    | none => simp [ladderRun,he] at ht
    | some u => simpa [ladderRun,he] using ht
  have hcn : c≠.escape := fun hh => hno (hh ▸ List.getElem_mem _)
  cases hc : c with
  | escape => exact (hcn hc).elim
  | one =>
    rw [hc,ladderStep,Option.some.injEq] at hstep
    subst t
    right
    change some (s.last-1)=some (olderLadderPred w (v+1)) at htoh
    exact (Option.some.inj htoh).symm.trans (congrArg (fun n => n-1) hsv)
  | zero =>
    rw [hc,ladderStep] at hstep
    split at hstep
    · rw [ho] at hstep
      change some (ladderAppend s (some (olderLadderPred w v)))=some t at hstep
      simp only [Option.some.injEq] at hstep
      subst t
      left
      exact (Option.some.inj htoh).symm
    · simp at hstep

end JSP960.RemovalTerminalLaw
