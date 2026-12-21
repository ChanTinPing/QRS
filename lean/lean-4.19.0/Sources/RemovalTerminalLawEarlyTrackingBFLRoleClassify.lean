module

public import RemovalTerminalLawEarlyTrackingBFLRoleFanCount
public import RemovalTerminalLawEarlyTrackingBFLRoleInitialClass
public import RemovalTerminalLawEarlyTrackingBFLRoleRootZero
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

theorem bflRole_max_prefix_is_full (M : ℕ) (hM : 3≤M) (p v : List LadderLetter)
    (hw : BFLBoundedWord M (p++v)) (hp : bflOuterMaximal M p) : v=[] := by
  have hE := escapeCount_append p v
  have hL : (p++v).length=p.length+v.length := List.length_append
  apply List.length_eq_zero_iff.mp
  rcases hw.2.2 with ⟨_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
    rcases hp with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> omega

/-- To classify a genuine role one truncates at its larger endpoint.
A length-boundary prefix cannot be a proper prefix of the full ladder. -/
theorem bflRole_truncate_at_edge (M : ℕ) (hM : 3≤M)
    (w : List LadderLetter) (t : LadderState) (hw : BFLBoundedWord M w)
    (hr : ladderRun emptyLadder w=some t)
    (y z : ℕ) (he : (y,z)∈t.edges) :
    ∃ p v s, w=p++v ∧ ladderRun emptyLadder p=some s ∧
      ladderRun s v=some t ∧ BFLBoundedWord M p ∧ s.last=z ∧ (y,z)∈s.edges ∧
        (bflOuterMaximal M p → v=[]) := by
  have ht := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hr).1
  have hZ := (ht.2.1 _ he).2
  have hF := (ht.2.1 _ he).1
  let p := w.take (z-1)
  let v := w.drop (z-1)
  have hSplit : p++v=w := List.take_append_drop _ _
  have hp := BFLBoundedWord_prefix M hM p v (hSplit.symm ▸ hw)
  obtain ⟨s,hs⟩ := ladderWordAllowed_constructor p hp.1
  have hv : ladderRun s v=some t := by rw [←hSplit,ladderRun_append,hs] at hr; exact hr
  have hLength := (ladder_count_exponents t w hr).1
  have hSL : s.last=z := by
    have H := (ladder_count_exponents s p hs).1
    have hpL : p.length=z-1 := by dsimp [p]; rw [List.length_take,Nat.min_eq_left (by omega)]
    omega
  have hsG := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hs).1
  have hS := (bflRole_run_old s t hsG v hv (y,z) (by simp [hSL])).mp he
  exact ⟨p,v,s,hSplit.symm,hs,hv,hp,hSL,hS,fun H => bflRole_max_prefix_is_full M hM p v (hSplit.symm ▸ hw) H⟩

/-- Terminal roles have one of these geometries. The tiny first-root
case uses a swapped 11 child, and is intentionally not an interior
append-zero role. -/
inductive BFLTerminalRole (M : ℕ) (w : List LadderLetter) (y z : ℕ) : Prop
  | firstRoot : y=0 → z=2 → w.length=1 → BFLTerminalRole M w y z
  | initialNear : 0<y → y+1=z → w[y-1]?=some .escape →
      BFLBoundedWord M (w++[.one]) → BFLTerminalRole M w y z
  | initialFar (p : List LadderLetter) : w=p++[.escape,.one] →
      p.length+1=y → y+2=z → BFLTerminalRole M w y z
  | outer : 0<y → w[y-1]?≠some .escape → bflOuterMaximal M w → BFLTerminalRole M w y z
  | ordinaryOne : y+1=z → BFLBoundedWord M (w++[.one]) → BFLTerminalRole M w y z
  | ordinaryZero : y+2≤z → BFLBoundedWord M (w++[.zero]) → BFLTerminalRole M w y z
  | fan (p : List LadderLetter) :
      0<p.length → y=p.length → w++[.zero]=p++fanBlock p M →
      escapeCount w≤1 →
      z=p.length+(if 3≤p.length ∧ p[p.length-3]?=some .escape then M-1 else M) →
      BFLTerminalRole M w y z

set_option maxHeartbeats 1300000 in
theorem bflRole_classify_terminal (M : ℕ) (hM : 3≤M)
    (w : List LadderLetter) (s : LadderState) (hW : BFLBoundedWord M w)
    (hr : ladderRun emptyLadder w=some s) (y : ℕ) (he : (y,s.last)∈s.edges) :
    BFLTerminalRole M w y s.last := by
  have hL := (ladder_count_exponents s w hr).1
  by_cases hy : y=0
  · subst y
    have hs := bflRole_firstRoot_support w s hW.1 hr s.last he
    exact .firstRoot rfl hs (by omega)
  have hsL : 2≤s.last := by
    have hG := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hr).1
    have h := (hG.2.1 _ he).1
    omega
  have hOld : olderLadderPred? w s.last=s.other := by
    unfold olderLadderPred?
    rw [show s.last-1=w.length by omega,List.take_length,hr]
    rfl
  have hI := bfl_marked_incoming M hM w s hr hW s.last hsL le_rfl
  rcases (hI.1 y).mp he with hadj|hold
  · by_cases hMark : w[y-1]?=some .escape
    · have hLast : w.getLast?=some .escape := by
        obtain ⟨p,hp⟩ := bflRole_marked_last_of_prefix w [] (by omega) (by
          simpa only [List.append_nil,show w.length-1=y-1 by omega] using hMark)
        rw [hp]
        simp [List.getLast?_append]
      exact .initialNear (by omega) (by omega) hMark
        (bflRole_append_one_word M hM w hW (bflRole_escape_tail_not_max M w hW hLast))
    · by_cases hm : bflOuterMaximal M w
      · exact .outer (by omega) hMark hm
      · exact .ordinaryOne (by omega) (bflRole_append_one_word M hM w hW hm)
  · have hv := hI.2.2 y hold
    rw [hOld] at hold
    by_cases hMark : w[y-1]?=some .escape
    · obtain ⟨p,hp,hY,hS⟩ := bflRole_initial_nonadjacent_class w s y hW.1 hr (by omega) hold hMark
      exact .initialFar p hp hY hS.symm
    · by_cases hm : bflOuterMaximal M w
      · exact .outer (by omega) hMark hm
      · rcases bflRole_noninitial_append_zero_or_fan M hM w s y hW hr (by omega) hold hMark hm
          with hchild|⟨p,hp,hP,hY⟩
        · exact .ordinaryZero hv.1 hchild
        · have hh := bflRole_fan_count_and_length M hM w p hW hm hp hP
          exact .fan p hp hY hP hh.1 (by omega)

end JSP960.RemovalTerminalLaw
