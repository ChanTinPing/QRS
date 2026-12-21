module

public import RemovalTerminalLawEarlyTrackingBFLMarkedSpan
public import RemovalTerminalLawEarlyTrackingBFLParents
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

def olderLadderPred? (w : List LadderLetter) (v : ℕ) : Option ℕ :=
  (ladderRun emptyLadder (w.take (v-1))).bind LadderState.other

theorem bfl_marked_incoming (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t) (hB : BFLBoundedWord M w)
    (v : ℕ) (hv : 2≤v) (hvt : v≤t.last) :
    (∀ x,(x,v)∈t.edges ↔ x=v-1 ∨ olderLadderPred? w v=some x) ∧
    (olderLadderPred? w v=none ↔ w[v-2]?=some .escape) ∧
    (∀ x,olderLadderPred? w v=some x →
        x+2≤v ∧ v≤x+(if 3≤x ∧ w[x-3]?=some .escape then M-1 else M)) := by
  have hlen := (ladder_count_exponents t w ht).1
  let p := w.take (v-1)
  have hsplit : p++w.drop (v-1)=w := List.take_append_drop _ _
  have hpB := BFLBoundedWord_prefix M hM p (w.drop (v-1)) (hsplit.symm ▸ hB)
  obtain ⟨s,hs⟩ := ladderWordAllowed_constructor p hpB.1
  have htail : ladderRun s (w.drop (v-1))=some t := by
    rw [←hsplit,ladderRun_append,hs] at ht
    exact ht
  have hplen : p.length=v-1 := by
    dsimp [p]
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have hsv : s.last=v := by
    have hh := (ladder_count_exponents s p hs).1
    omega
  have hpne : p≠[] := by intro hh; simp [hh] at hplen; omega
  have hs0 : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  have hsg := (ladderRun_good_count _ _ _ hs0 hs).1
  have ho : olderLadderPred? w v=s.other := by
    unfold olderLadderPred?
    change (ladderRun emptyLadder p).bind LadderState.other=s.other
    rw [hs]
    rfl
  rw [ho]
  refine ⟨?_,?_,?_⟩
  · intro x
    have he : (x,v)∈t.edges ↔ (x,v)∈s.edges :=
      ⟨fun hx => ladderRun_only_new_larger_endpoint s t _ hsg htail _ hx hsv.ge,
        fun hx => ladderRun_edges_mono s t _ htail hx⟩
    rw [he,←hsv,ladderRun_last_predecessors p s hs hpne]
    simp [Option.mem_def]
  · have hi : v-2<w.length := by omega
    have hcat : p=(w.take (v-2))++[w[v-2]] := by
      change w.take (v-1)=_
      rw [show v-1=v-2+1 by omega, List.take_succ_eq_append_getElem hi]
    rw [hcat] at hs
    rw [ladderRun_snoc_other_none _ _ _ _ hs,List.getElem?_eq_getElem hi,
      Option.some.injEq]
  · intro x hx
    obtain ⟨u,z,_,hxu,hsl⟩ := ladder_tail_of_present_other p s x hs hx
    have hlow : x+2≤v := by omega
    have hidx : x-3 < v-1 := by omega
    have hm : p[x-3]?=w[x-3]? := by
      change (w.take (v-1))[x-3]?=_
      simp [hidx]
    have hspan := bfl_older_predecessor_span_marked M hM p s hs hpB x hx
    exact ⟨hlow,by simpa only [hsv,hm] using hspan⟩

theorem bfl_marked_step (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (hB : BFLBoundedWord M w) (v : ℕ) (hv : 1≤v) (hw : v≤w.length) :
    olderLadderPred? w (v+1) =
      match w[v-1] with
      | .escape => none
      | .one => some (v-1)
      | .zero => olderLadderPred? w v := by
  let p := w.take (v-1)
  have hpapp : p++w.drop (v-1)=w := List.take_append_drop _ _
  have hpB := BFLBoundedWord_prefix M hM p (w.drop (v-1)) (hpapp.symm ▸ hB)
  obtain ⟨s,hs⟩ := ladderWordAllowed_constructor p hpB.1
  have hi : v-1<w.length := by omega
  let c := w[v-1]
  have hcat : w.take ((v+1)-1)=p++[c] := by
    rw [show (v+1)-1=(v-1)+1 by omega,List.take_succ_eq_append_getElem hi]
  have hsf : s.last=v := by
    have H := (ladder_count_exponents s p hs).1
    dsimp [p] at H
    rw [List.length_take, Nat.min_eq_left (by omega)] at H
    omega
  have hptB := BFLBoundedWord_prefix M hM (w.take ((v+1)-1)) (w.drop ((v+1)-1))
    ((List.take_append_drop _ _).symm ▸ hB)
  obtain ⟨t,ht⟩ := ladderWordAllowed_constructor _ hptB.1
  unfold olderLadderPred?
  change _ = (match c with
    | .escape => none
    | .one => some (v-1)
    | .zero => (ladderRun emptyLadder p).bind LadderState.other)
  rw [ht,hs]
  rw [hcat,ladderRun_append,hs] at ht
  cases hc : c with
  | escape =>
    simp [hc,ladderRun,ladderStep,Option.some.injEq] at ht
    subst t
    rfl
  | one =>
    simp [hc,ladderRun,ladderStep,Option.some.injEq] at ht
    subst t
    simp [ladderAppend,hsf]
  | zero =>
    cases ho : s.other with
    | none => simp [hc,ladderRun,ladderStep,ho] at ht
    | some x =>
      simp [hc,ladderRun,ladderStep,ho,Option.some.injEq] at ht
      replace ht := ht.2
      subst t
      simp [ladderAppend,ho]

/-- The escape-created row a cuts every later true edge at a-1. -/
theorem bfl_marked_cut (w : List LadderLetter) (t : LadderState)
    (ht : ladderRun emptyLadder w=some t) (a : ℕ) (ha : 2≤a)
    (he : w[a-2]?=some .escape) :
    ∀ x v, (x,v)∈t.edges → a≤v → a-1≤x := by
  have hi : a-2<w.length := by
    by_contra hh
    simp [List.getElem?_eq_none (by omega : w.length≤a-2)] at he
  have hread : w[a-2]=.escape := by simpa [List.getElem?_eq_getElem hi] using he
  let p := w.take (a-2)
  let r := w.drop (a-2+1)
  have hsplit : p++[.escape]++r=w := by
    dsimp [p,r]
    rw [←hread,←List.take_succ_eq_append_getElem hi,List.take_append_drop]
  rw [←hsplit,List.append_assoc,ladderRun_append] at ht
  cases hs : ladderRun emptyLadder p with
  | none => simp [hs] at ht
  | some s =>
    rw [hs] at ht
    have hs0 : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
    have hsg := (ladderRun_good_count _ _ _ hs0 hs).1
    have hlast := (ladder_count_exponents s p hs).1
    dsimp [p] at hlast
    rw [List.length_take,Nat.min_eq_left hi.le] at hlast
    intro x v hv hv'
    have cut := ladder_cut_from_escape s t r hsg ht (x,v) hv
    change ¬ (x<s.last ∧ s.last<v) at cut
    omega

end JSP960.RemovalTerminalLaw
