module

public import RemovalTerminalLawEarlyTrackingBFLRoleWord
public import RemovalTerminalLawEarlyTrackingBFLRoleInterior
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

theorem bflRole_zero_run_preserves_other (s t : LadderState) (k : ℕ)
    (h : ladderRun s (List.replicate k .zero)=some t) :
    t.other=s.other := by
  induction k generalizing s with
  | zero => have H : s=t := Option.some.inj h; subst t; rfl
  | succ k ih =>
    rw [List.replicate_succ] at h
    cases hu : ladderStep s .zero with
    | none => simp [ladderRun,hu] at h
    | some u =>
      have hR : ladderRun u (List.replicate k .zero)=some t := by simpa [ladderRun,hu] using h
      have hs : u.other=s.other := by
        by_cases hs' : 3≤s.last
        · cases hx : s.other with
          | none => simp [ladderStep,hs',hx] at hu
          | some j =>
            have hJ : ladderAppend s (some j)=u := by simpa [ladderStep,hs',hx] using hu
            subst u
            simp [ladderAppend]
        · simp [ladderStep,hs'] at hu
      exact (ih u hR).trans hs

theorem bflRole_fan_terminal_strip (M : ℕ) (hM : 3≤M) (w p : List LadderLetter)
    (h : w++[.zero]=p++fanBlock p M) :
    let k := if 3≤p.length ∧ p[p.length-3]?=some .escape then M-3 else M-2
    w=p++(.one::List.replicate k .zero) := by
  let m := if 3≤p.length ∧ p[p.length-3]?=some .escape then M-2 else M-1
  let k := if 3≤p.length ∧ p[p.length-3]?=some .escape then M-3 else M-2
  have hm : m=k+1 := by unfold m k; split <;> omega
  change w=p++(.one::List.replicate k .zero)
  apply List.append_cancel_right (bs:=[.zero])
  change w++[.zero]=p++(.one::List.replicate m .zero) at h
  rw [hm,List.replicate_succ'] at h
  rw [List.append_assoc]
  exact h

theorem bflRole_fan_terminal_parent (M : ℕ) (hM : 3≤M) (w p : List LadderLetter)
    (s : LadderState) (hw : LadderWordAllowed w) (hr : ladderRun emptyLadder w=some s)
    (hf : w++[.zero]=p++fanBlock p M) :
    s.other=some p.length := by
  let k := if 3≤p.length ∧ p[p.length-3]?=some .escape then M-3 else M-2
  have he : w=p++(.one::List.replicate k .zero) := bflRole_fan_terminal_strip M hM w p hf
  rw [he] at hw hr
  obtain ⟨u,hu⟩ := ladderWordAllowed_constructor p (ladderWordAllowed_prefix p _ hw)
  rw [ladderRun_append,hu] at hr
  have hRun : ladderRun (ladderAppend u (some (u.last-1))) (List.replicate k .zero)=some s := hr
  have hm := bflRole_zero_run_preserves_other _ _ k hRun
  have hL := (ladder_count_exponents u p hu).1
  simpa [ladderAppend,show u.last-1=p.length by omega] using hm

theorem bflRole_noninitial_no_escape_one_suffix (w : List LadderLetter) (s : LadderState)
    (y : ℕ) (hr : ladderRun emptyLadder w=some s) (ho : s.other=some y)
    (hY : w[y-1]?≠some .escape) :
    ∀ p,w≠p++[.escape,.one] := by
  intro p hp
  apply hY
  have hP : w=(p++[.escape])++[.one] := by rw [hp,List.append_assoc]; rfl
  rw [hP,ladderRun_append] at hr
  cases hu : ladderRun emptyLadder (p++[.escape]) with
  | none => simp [hu] at hr
  | some t =>
    simp only [hu,Option.bind_some,ladderRun,ladderStep,Option.some.injEq] at hr
    have hs : ladderAppend t (some (t.last-1))=s := hr
    subst s
    have hlast := (ladder_count_exponents t (p++[.escape]) hu).1
    simp only [List.length_append,List.length_singleton] at hlast
    change some (t.last-1)=some y at ho
    have hy : y-1=p.length := by have := Option.some.inj ho; omega
    rw [hp,hy,List.getElem?_append_right le_rfl]
    simp

theorem bflRole_noninitial_append_zero_or_fan (M : ℕ) (hM : 3≤M)
    (w : List LadderLetter) (s : LadderState) (y : ℕ)
    (hw : BFLBoundedWord M w) (hr : ladderRun emptyLadder w=some s)
    (hy : 0<y) (ho : s.other=some y) (hY : w[y-1]?≠some .escape)
    (hm : ¬bflOuterMaximal M w) :
    BFLBoundedWord M (w++[.zero]) ∨
      ∃ p,0<p.length ∧ w++[.zero]=p++fanBlock p M ∧ y=p.length := by
  classical
  by_cases h : ∃ p,0<p.length ∧ w++[.zero]=p++fanBlock p M
  · obtain ⟨p,hp,hF⟩ := h
    exact Or.inr ⟨p,hp,hF,Option.some.inj (ho.symm.trans
      (bflRole_fan_terminal_parent M hM w p s hw.1 hr hF))⟩
  · have hL : 2≤w.length := by
      obtain ⟨p,k,hp,hy',_⟩ := ladder_tail_of_present_other w s y hr ho
      rw [hp]; simp; omega
    have he : ∀ l,w≠l++[.escape] := by
      intro l hl
      rw [hl] at hr
      have hN := (ladderRun_snoc_other_none _ _ _ _ hr).mpr rfl
      rw [hN] at ho
      cases ho
    exact Or.inl (bflRole_append_zero_word M w hL hw hm he
      (bflRole_noninitial_no_escape_one_suffix w s y hr ho hY) (fun p hp hh => h ⟨p,hp,hh⟩))

end JSP960.RemovalTerminalLaw
