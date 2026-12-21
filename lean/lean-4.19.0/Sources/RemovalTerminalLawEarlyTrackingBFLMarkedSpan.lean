module

public import RemovalTerminalLawEarlyTrackingBFLOuterBalance
@[expose] public section

namespace JSP960.RemovalTerminalLaw

/-- A present older predecessor is precisely the start label of the
last one-followed-by-zeros run, even when earlier positions are escapes. -/
theorem ladder_tail_of_present_other (w : List LadderLetter) (s : LadderState) (x : ℕ)
    (h : ladderRun emptyLadder w=some s) (hx : s.other=some x) :
    ∃ p z, w=p++[.one]++List.replicate z .zero ∧ x=p.length ∧
      s.last=p.length+z+2 := by
  induction w using List.reverseRecOn generalizing s with
  | nil =>
    have hs : s=emptyLadder := by simpa [ladderRun] using h.symm
    subst s
    simp [emptyLadder] at hx
  | append_singleton u c ih =>
    rw [ladderRun_append] at h
    cases hu : ladderRun emptyLadder u with
    | none => simp [hu] at h
    | some t =>
      have hs : ladderStep t c=some s := by
        cases hh : ladderStep t c with
        | none => simp [hu,ladderRun,hh] at h
        | some a => simpa [hu,ladderRun,hh] using h
      have ht := (ladder_count_exponents t u hu).1
      cases c with
      | escape =>
        simp only [ladderStep,Option.some.injEq] at hs
        subst s
        simp [ladderAppend] at hx
      | one =>
        simp only [ladderStep,Option.some.injEq] at hs
        subst s
        refine ⟨u,0,by simp,?_,?_⟩
        · change some (t.last-1)=some x at hx
          have ho := Option.some.inj hx
          omega
        · change t.last+1=u.length+0+2
          omega
      | zero =>
        simp only [ladderStep] at hs
        split at hs
        · cases ho : t.other with
          | none => simp [ho] at hs
          | some y =>
            rw [ho] at hs
            change some (ladderAppend t (some y))=some s at hs
            simp only [Option.some.injEq] at hs
            subst s
            have hy : y=x := Option.some.inj hx
            subst y
            obtain ⟨p,z,hw,hpx,hl⟩ := ih t hu ho
            refine ⟨p,z+1,?_,hpx,?_⟩
            · rw [hw,List.replicate_succ']
              simp [List.append_assoc]
            · change t.last+1=_
              omega
        · simp at hs

/-- Present predecessor span, with the stronger M−1 ceiling exactly
when the relevant earlier letter is an escape. This removes a potential
missing-transition issue in the one-escape outer boundary case. -/
theorem bfl_older_predecessor_span_marked (M : ℕ) (hM : 3≤M)
    (w : List LadderLetter) (s : LadderState) (h : ladderRun emptyLadder w=some s)
    (hB : BFLBoundedWord M w) (x : ℕ) (hx : s.other=some x) :
    s.last≤x+(if 3≤x ∧ w[x-3]?=some .escape then M-1 else M) := by
  obtain ⟨p,z,hw,hx',hl⟩ := ladder_tail_of_present_other w s x h hx
  let marked := 3≤p.length ∧ p[p.length-3]?=some .escape
  have hmEq : (3≤x ∧ w[x-3]?=some .escape) ↔ marked := by
    rw [hx']
    by_cases h3 : 3≤p.length
    · have hlt : p.length-3<p.length := by omega
      have hh := List.getElem?_append_left (l₁:=p) (l₂:=[.one]++List.replicate z .zero) hlt
      rw [←List.append_assoc] at hh
      rw [hw,hh]
    · simp [marked,h3]
  simp only [hmEq]
  let r := if marked then M-2 else M-1
  have hrpos : 0<r := by dsimp [r]; split <;> omega
  by_contra hbad
  have hz : r≤z := by
    dsimp [r]
    by_cases hm : marked <;> simp [hm] at hbad ⊢ <;> omega
  have hp : 0<p.length := by
    by_contra hn
    have hp' : p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p
    have hz' : z=1+(z-1) := by omega
    have hword : w=[.one]++[.zero]++List.replicate (z-1) .zero := by
      rw [hw]
      conv_lhs => rw [hz']
      simp [List.replicate_add]
    exact hB.1.1 ⟨[.one],List.replicate (z-1) .zero,by simp,hword⟩
  have hz' : z=r+(z-r) := by omega
  have hfan : containsLadderFan w M := by
    refine ⟨p,List.replicate (z-r) .zero,hp,?_⟩
    have hblock : fanBlock p M = .one :: List.replicate r .zero := by rfl
    rw [hw,hblock]
    simp only [List.append_assoc, List.singleton_append]
    calc
      p ++ .one :: List.replicate z .zero =
          p ++ .one :: List.replicate (r+(z-r)) .zero := by
        exact congrArg (fun k => p ++ .one :: List.replicate k .zero) hz'
      _ = _ := by simp only [List.replicate_add,List.cons_append]
  exact hB.2.1 hfan

end JSP960.RemovalTerminalLaw
