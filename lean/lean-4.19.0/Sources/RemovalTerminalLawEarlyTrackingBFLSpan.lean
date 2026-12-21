module

public import RemovalTerminalLawEarlyTrackingBFLZigzag
public import RemovalTerminalLawEarlyTrackingBFLWords
@[expose] public section

namespace JSP960.RemovalTerminalLaw

/-- In a no-escape ladder the older predecessor records the beginning
of the final one-then-zeros run, not an unconstrained ancient label. -/
theorem ladder_noescape_tail (w : List LadderLetter) (s : LadderState)
    (h : ladderRun emptyLadder w=some s) (hne : w≠[]) (hno : .escape∉w) :
    ∃ p z, w=p++[.one]++List.replicate z .zero ∧
      s.other=some p.length ∧ s.last=p.length+z+2 := by
  induction w using List.reverseRecOn generalizing s with
  | nil => exact (hne rfl).elim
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
      | escape => exact (hno (by simp)).elim
      | one =>
        simp only [ladderStep,Option.some.injEq] at hs
        subst s
        refine ⟨u,0,by simp,?_,?_⟩
        · simp [ladderAppend,ht,Nat.add_comm]
        · change t.last+1=u.length+0+2
          omega
      | zero =>
        have hnu : u≠[] := by
          intro h'
          subst u
          have hh : t=emptyLadder := by simpa [ladderRun] using hu.symm
          subst t
          simp [ladderStep,emptyLadder] at hs
        have hn0 : .escape∉u := fun hm => hno (List.mem_append_left _ hm)
        obtain ⟨p,z,hw,ho,hl⟩ := ih t hu hnu hn0
        simp only [ladderStep] at hs
        split at hs
        · rw [ho] at hs
          change some (ladderAppend t (some p.length))=some s at hs
          simp only [Option.some.injEq] at hs
          subst s
          refine ⟨p,z+1,?_,rfl,?_⟩
          · rw [hw,List.replicate_succ']
            simp [List.append_assoc]
          · change t.last+1=_
            omega
        · simp at hs

/-- A genuine no-escape BFL ladder has no old predecessor beyond M
labels back. The split observes the precise word condition at the
same chosen start p and handles the missing fan at root 0. -/
theorem bfl_noescape_older_predecessor_span (M : ℕ) (hM : 3≤M)
    (w : List LadderLetter) (s : LadderState) (h : ladderRun emptyLadder w=some s)
    (hB : BFLBoundedWord M w) (hno : .escape∉w) (x : ℕ) (hx : x∈s.other) :
    s.last≤x+M := by
  have hne : w≠[] := by
    intro hh
    subst w
    have hs : s=emptyLadder := by simpa [ladderRun] using h.symm
    subst s
    simp [emptyLadder] at hx
  obtain ⟨p,z,hw,ho,hl⟩ := ladder_noescape_tail w s h hne hno
  have hx' : p.length=x := by
    rw [ho] at hx
    simpa using hx
  by_contra hspan
  have hz : M-1≤z := by omega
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
  have hpne : ¬(3≤p.length ∧ p[p.length-3]?=some .escape) := by
    intro hh
    have hp' : .escape∈p := List.mem_of_getElem? hh.2
    apply hno
    rw [hw]
    exact List.mem_append_left _ (List.mem_append_left _ hp')
  have hz' : z=(M-1)+(z-(M-1)) := by omega
  have hfan : containsLadderFan w M := by
    refine ⟨p,List.replicate (z-(M-1)) .zero,hp,?_⟩
    rw [hw,fanBlock,ite_eq_right hpne,hz',List.replicate_add]
    simp [List.append_assoc]
  exact hB.2.1 hfan

end JSP960.RemovalTerminalLaw
