module

public import BookPrivateCavityBFLForwardExceptional
public import RemovalTerminalLawEarlyTrackingBFLWords
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival
open scoped BigOperators

theorem ladderStep_other_lt_penultimate (s t : LadderState) (c : LadderLetter)
    (hs : LadderGood s) (h : ladderStep s c = some t) {x : ℕ}
    (hx : t.other = some x) : x < t.last-1 := by
  cases c with
  | escape =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    contradiction
  | one =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    change some (s.last-1)=some x at hx
    obtain rfl := Option.some.inj hx
    have := hs.1
    change s.last-1 < (s.last+1)-1
    omega
  | zero =>
    simp only [ladderStep] at h
    split at h
    · cases he : s.other with
      | none => simp [he] at h
      | some y =>
        rw [he] at h
        change some (ladderAppend s (some y))=some t at h
        obtain rfl := Option.some.inj h
        change some y=some x at hx
        obtain rfl := Option.some.inj hx
        change y < (s.last+1)-1
        have hy := hs.2.2 y (by simp [he])
        omega
    · simp at h

theorem ladderRun_other_lt_penultimate (p : List LadderLetter) (s : LadderState)
    (h : ladderRun emptyLadder p=some s) {x : ℕ} (hx : s.other=some x) :
    x < s.last-1 := by
  have hne : p ≠ [] := by
    rintro rfl
    simp only [ladderRun,Option.some.injEq] at h
    subst s
    contradiction
  let c := p.getLast hne
  have hp : p.dropLast++[c]=p := List.dropLast_append_getLast hne
  rw [← hp,ladderRun_append] at h
  cases hs : ladderRun emptyLadder p.dropLast with
  | none => simp [hs] at h
  | some z =>
    have hz := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hs).1
    have ht : ladderStep z c = some s := by
      cases hh : ladderStep z c with
      | none => simp [hs,ladderRun,hh] at h
      | some u => simpa [hs,ladderRun,hh] using h
    exact ladderStep_other_lt_penultimate z s c hz ht hx

theorem ladderRun_present_other_of_last_not_escape (p : List LadderLetter) (s : LadderState)
    (hp : p ≠ []) (h : ladderRun emptyLadder p=some s)
    (hLast : p.getLast? ≠ some .escape) : ∃ x, s.other = some x := by
  cases he : s.other with
  | some x => exact ⟨x,rfl⟩
  | none =>
    let c := p.getLast hp
    have hr : p.dropLast++[c]=p := List.dropLast_append_getLast hp
    have hn := (ladderRun_snoc_other_none emptyLadder s p.dropLast c
      (by rwa [hr])).mp he
    exact (hLast (by rw [← hr,hn]; simp)).elim

theorem marked_fan_prefix_word (p : List LadderLetter)
    (hAllow : LadderWordAllowed p) (hOne : escapeCount p ≤ 1)
    (hMarked : 3 ≤ p.length ∧ p[p.length-3]? = some .escape) :
    ∃ p₀, p = p₀++[.escape,.one,.one] := by
  have hl := hMarked.1
  let m := p.length-3
  let p₀ := p.take m
  let q := p.drop m
  have hq : q.length=3 := by simp [q,m]; omega
  have hp₀ : p₀.length=m := by simp [p₀,m]
  have hr : p₀++q=p := List.take_append_drop m p
  have triple (q : List LadderLetter) (hq : q.length=3) : ∃ a b c, q=[a,b,c] := by
    cases q with
    | nil => simp at hq
    | cons a q =>
      cases q with
      | nil => simp at hq
      | cons b q =>
        cases q with
        | nil => simp at hq
        | cons c q =>
          have hlen : q.length=0 := by
            change Nat.succ (Nat.succ (Nat.succ q.length)) = 3 at hq
            omega
          obtain rfl := List.length_eq_zero_iff.mp hlen
          exact ⟨a,b,c,rfl⟩
  obtain ⟨a,b,c,hq'⟩ := triple q hq
  have he : a=.escape := by
    have h := hMarked.2
    change p[m]? = some .escape at h
    rw [← hp₀,← hr,hq'] at h
    rw [List.getElem?_append_right (by omega),Nat.sub_self] at h
    simpa using h
  subst a
  have hb : b=.one := by
    cases b with
    | one => rfl
    | zero =>
      exact (hAllow.2.2.1 ⟨p₀,[c],by rw [←hr,hq']; simp⟩).elim
    | escape =>
      rw [← hr,hq',escapeCount_append] at hOne
      have hh : 2 ≤ escapeCount [.escape,.escape,c] := by
        cases c <;> decide
      omega
  subst b
  have hc : c=.one := by
    cases c with
    | one => rfl
    | zero =>
      exact (hAllow.2.2.2.1 ⟨p₀,[],by rw [←hr,hq']; simp⟩).elim
    | escape =>
      exact (hAllow.2.2.2.2 ⟨p₀,[],by rw [←hr,hq']; simp⟩).elim
  subst c
  exact ⟨p₀,by rw [←hr,hq']⟩

theorem bfl_forward_side_core_from_fanBlock (M : ℕ) (hM : 3≤M)
    (p : List LadderLetter) (t : LadderState) (hp : p≠[])
    (hAllowed : LadderWordAllowed p) (hOne : escapeCount p ≤ 1)
    (hLast : p.getLast? ≠ some .escape)
    (hRun : ladderRun emptyLadder (p++fanBlock p (M-1)) = some t) :
    ∃ (k : ℕ) (F : ForwardSideFan k) (I : Finset ℕ),
      k+1=M-1 ∧ forwardCoreTests t I = F.edges := by
  by_cases hMark : 3≤p.length ∧ p[p.length-3]?=some .escape
  · obtain ⟨p₀,he⟩ := marked_fan_prefix_word p hAllowed hOne hMark
    have hP₀ := ladderWordAllowed_prefix p₀ [.escape,.one,.one] (he ▸ hAllowed)
    obtain ⟨s,hs⟩ := ladderWordAllowed_constructor p₀ hP₀
    have hsg := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hs).1
    have hB : fanBlock p (M-1) = .one :: List.replicate (M-3) .zero := by
      rw [fanBlock,ite_eq_left hMark,show M-1-2=M-3 by omega]
    have hRun' : ladderRun s (.escape :: .one :: .one :: .one :: List.replicate (M-3) .zero) =
        some t := by
      rw [hB,he,List.append_assoc,ladderRun_append,hs] at hRun
      exact hRun
    exact ⟨M-3+1,exceptionalForwardSideFan s.last (M-3),_,
      by omega,exceptionalForwardSide_actual_core s t (M-3) hsg hRun'⟩
  · obtain ⟨s,hs⟩ := ladderWordAllowed_constructor p hAllowed
    obtain ⟨ℓ,hℓ⟩ := ladderRun_present_other_of_last_not_escape p s hp hs hLast
    have hStrict := ladderRun_other_lt_penultimate p s hs hℓ
    have hBin : fanBlock p (M-1) = .one :: List.replicate (M-2) .zero := by
      rw [fanBlock,ite_eq_right hMark,show M-1-1=M-2 by omega]
    have hRun' : ladderRun s (.one :: List.replicate (M-2) .zero)=some t := by
      rw [hBin,ladderRun_append,hs] at hRun
      exact hRun
    have hb : 2 ≤ s.last := by
      have h := (ladder_count_exponents s p hs).1
      have := List.length_pos_iff.mpr hp
      omega
    exact ⟨M-2,regularForwardSideFan s.last ℓ (M-2) hb hStrict,_,
      by omega,regularForwardSide_actual_core p s t (M-2) ℓ hs hp hStrict hℓ hRun'⟩

end JSP960.BookPrivateCavity

