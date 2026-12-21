module

public import RemovalTerminalLawEarlyTrackingBFLRoleBase
public import RemovalTerminalLawEarlyTrackingBFLRoleTerminal
public import RemovalTerminalLawEarlyTrackingBFLRoleInterior
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity
open scoped BigOperators

theorem bflRole_append_no_new_root_zero (s : LadderState) (v : Option ℕ)
    (hL : 1≤s.last) (hV : v≠some 0) :
    (ladderAppend s v).other≠some 0 ∧
      ∀ i,(0,i)∈(ladderAppend s v).edges ↔ (0,i)∈s.edges := by
  refine ⟨hV,fun i => ?_⟩
  have hd : (0,i)≠(s.last,s.last+1) := by
    intro h
    have h' := congrArg Prod.fst h
    omega
  cases v with
  | none => simp [ladderAppend,hd]
  | some v =>
    have hV' : v≠0 := fun h => hV (congrArg some h)
    have ht : (0,i)≠(v,s.last+1) := by
      intro h
      exact hV' (congrArg Prod.fst h).symm
    simp [ladderAppend,hd,ht]

theorem bflRole_step_no_new_root_zero (s t : LadderState) (c : LadderLetter)
    (hL : 2≤s.last) (hV : s.other≠some 0)
    (hr : ladderStep s c=some t) :
    t.other≠some 0 ∧ ∀ i,(0,i)∈t.edges ↔ (0,i)∈s.edges := by
  cases c with
  | escape =>
    have hT : ladderAppend s none=t := Option.some.inj hr
    subst t
    exact bflRole_append_no_new_root_zero s none (by omega) (by simp)
  | one =>
    have hT : ladderAppend s (some (s.last-1))=t := Option.some.inj hr
    subst t
    apply bflRole_append_no_new_root_zero s (some (s.last-1)) (by omega)
    simp; omega
  | zero =>
    by_cases hh : 3≤s.last
    · cases ho : s.other with
      | none => simp [ladderStep,hh,ho] at hr
      | some v =>
        have hT : ladderAppend s (some v)=t := by simpa [ladderStep,hh,ho] using hr
        subst t
        exact bflRole_append_no_new_root_zero s (some v) (by omega) (by simpa [ho] using hV)
    · simp [ladderStep,hh] at hr

theorem bflRole_run_no_new_root_zero (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (hL : 2≤s.last) (hV : s.other≠some 0)
    (hr : ladderRun s w=some t) :
    t.other≠some 0 ∧ ∀ i,(0,i)∈t.edges ↔ (0,i)∈s.edges := by
  induction w generalizing s with
  | nil =>
    have hh : s=t := Option.some.inj hr
    subst t
    exact ⟨hV,fun _ => Iff.rfl⟩
  | cons c w ih =>
    cases hx : ladderStep s c with
    | none => simp [ladderRun,hx] at hr
    | some u =>
      have p := bflRole_step_no_new_root_zero s u c hL hV hx
      have hU := ladderStep_good_count s u c hs hx
      have hR : ladderRun u w=some t := by simpa [ladderRun,hx] using hr
      exact ⟨(ih u hU.1 (by omega) p.1 hR).1,
        fun i => ((ih u hU.1 (by omega) p.1 hR).2 i).trans (p.2 i)⟩

theorem bflRole_two_stage_root_zero (c d : LadderLetter) (u : LadderState)
    (hc : c≠.zero) (hd : d≠.zero)
    (hr : ladderRun emptyLadder [c,d] = some u) :
    2≤u.last ∧ u.other≠some 0 ∧ ∀ z,(0,z)∈u.edges → z=2 := by
  cases c <;> cases d <;> simp_all [ladderRun,ladderStep,ladderAppend,emptyLadder]
  all_goals (subst u; simp)

theorem bflRole_firstRoot_support (w : List LadderLetter) (t : LadderState)
    (hW : LadderWordAllowed w) (hr : ladderRun emptyLadder w=some t) :
    ∀ z,(0,z)∈t.edges → z=2 := by
  rcases w with _|⟨c,wl⟩
  · have h : emptyLadder=t := Option.some.inj hr
    subst t
    simp [emptyLadder]
  have hc : c≠.zero := by
    rintro rfl
    exact hW.1 ⟨[],wl,by simp,rfl⟩
  rcases wl with _|⟨d,rest⟩
  · cases c <;> simp_all [ladderRun,ladderStep,ladderAppend,emptyLadder] <;> subst t <;> simp
  have hd : d≠.zero := by
    rintro rfl
    exact hW.1 ⟨[c],rest,by simp,rfl⟩
  have hW' : LadderWordAllowed ([c,d]++rest) := hW
  obtain ⟨u,hu⟩ := ladderWordAllowed_constructor [c,d] (ladderWordAllowed_prefix [c,d] rest hW')
  have ht : ladderRun u rest=some t := by
    change ladderRun emptyLadder ([c,d]++rest)=some t at hr
    rw [ladderRun_append,hu] at hr
    exact hr
  have hUg := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hu).1
  have hG := bflRole_two_stage_root_zero c d u hc hd hu
  have h := bflRole_run_no_new_root_zero u t rest hUg hG.1 hG.2.1 ht
  exact fun z hz => hG.2.2 z ((h.2 z).mp hz)

end JSP960.RemovalTerminalLaw
