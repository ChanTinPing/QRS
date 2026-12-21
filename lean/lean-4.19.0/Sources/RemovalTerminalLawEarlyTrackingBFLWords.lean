module

public import RemovalTerminalLawEarlyTrackingBFL
@[expose] public section

namespace JSP960.RemovalTerminalLaw

def escapeCount (w : List LadderLetter) : ℕ := (w.filter (·=.escape)).length

def wordContains (w block : List LadderLetter) : Prop :=
  ∃ l r, w=l++block++r

theorem wordContains_append_right {w block : List LadderLetter} (h : wordContains w block)
    (tail : List LadderLetter) : wordContains (w++tail) block := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨l,r++tail,by simp [List.append_assoc]⟩

def initialZero (w : List LadderLetter) : Prop :=
  ∃ p t, p.length<2 ∧ w=p++[.zero]++t

def LadderWordAllowed (w : List LadderLetter) : Prop :=
  ¬initialZero w ∧ escapeCount w≤2 ∧
  ¬wordContains w [.escape,.zero] ∧ ¬wordContains w [.escape,.one,.zero] ∧
  ¬wordContains w [.escape,.one,.escape]

def fanBlock (p : List LadderLetter) (f : ℕ) : List LadderLetter :=
  .one :: List.replicate
    (if 3≤p.length ∧ p[p.length-3]?=some .escape then f-2 else f-1) .zero

/-- The BFL word form of a fan: the earlier escape marker changes the
number of required trailing zeros by one. -/
def containsLadderFan (w : List LadderLetter) (f : ℕ) : Prop :=
  ∃ p t, 0<p.length ∧ w=p++fanBlock p f++t

theorem containsLadderFan_append_right {w : List LadderLetter} {f : ℕ}
    (h : containsLadderFan w f) (t : List LadderLetter) :
    containsLadderFan (w++t) f := by
  obtain ⟨p,r,hp,rfl⟩ := h
  exact ⟨p,r++t,hp,by simp [List.append_assoc]⟩

/-- The three e-count-dependent length restrictions of the BFL family. -/
def ladderLengthCap (M : ℕ) (w : List LadderLetter) : Prop :=
  (escapeCount w=0 ∧ w.length≤3*M-1) ∨
  (escapeCount w=1 ∧ w.length≤2*M ∧ (w.length=2*M → w.getLast?≠some .escape)) ∨
  (escapeCount w=2 ∧ w.length≤M+1 ∧ (w.length=M+1 → w.getLast?≠some .escape))

def BFLBoundedWord (M : ℕ) (w : List LadderLetter) : Prop :=
  LadderWordAllowed w ∧ ¬containsLadderFan w M ∧ ladderLengthCap M w

theorem escapeCount_append (u v : List LadderLetter) :
    escapeCount (u++v)=escapeCount u+escapeCount v := by
  simp [escapeCount]

theorem ladderWordAllowed_prefix (u v : List LadderLetter)
    (h : LadderWordAllowed (u++v)) : LadderWordAllowed u := by
  obtain ⟨hz,he,h0,h10,h1e⟩ := h
  refine ⟨?_,?_,fun hu => h0 (wordContains_append_right hu v),
    fun hu => h10 (wordContains_append_right hu v),fun hu => h1e (wordContains_append_right hu v)⟩
  · rintro ⟨p,t,hp,rfl⟩
    exact hz ⟨p,t++v,hp,by simp [List.append_assoc]⟩
  · rw [escapeCount_append] at he
    omega

theorem ladderLengthCap_prefix (M : ℕ) (hM : 3≤M) (u v : List LadderLetter)
    (h : ladderLengthCap M (u++v)) : ladderLengthCap M u := by
  have hlen : (u++v).length=u.length+v.length := List.length_append
  have he : escapeCount (u++v)=escapeCount u+escapeCount v := escapeCount_append _ _
  have hboundary (K : ℕ) (h₀ : (u++v).length≤K)
      (h₁ : (u++v).length=K → (u++v).getLast?≠some .escape) :
      u.length=K → u.getLast?≠some .escape := by
    intro h'
    have hv : v.length=0 := by omega
    have hnil : v=[] := List.length_eq_zero_iff.mp hv
    subst v
    simpa using h₁ (by simpa using h')
  rcases h with ⟨h0,hk⟩|⟨h1,hk,hl⟩|⟨h2,hk,hl⟩
  · exact Or.inl ⟨by omega,by omega⟩
  · by_cases hcase : escapeCount u=0
    · exact Or.inl ⟨hcase,by omega⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,hboundary (2*M) hk hl⟩)
  · by_cases hcase : escapeCount u=0
    · exact Or.inl ⟨hcase,by omega⟩
    by_cases hcase' : escapeCount u=1
    · exact Or.inr (Or.inl ⟨hcase',by omega,by intro hh; omega⟩)
    · exact Or.inr (Or.inr ⟨by omega,by omega,hboundary (M+1) hk hl⟩)

/-- The finite ladder family is prefix-closed, including at the exact
escape-dependent terminal lengths. -/
theorem BFLBoundedWord_prefix (M : ℕ) (hM : 3≤M) (u v : List LadderLetter)
    (h : BFLBoundedWord M (u++v)) : BFLBoundedWord M u :=
  ⟨ladderWordAllowed_prefix u v h.1,
    (fun hf => h.2.1 (containsLadderFan_append_right hf v)),
    ladderLengthCap_prefix M hM u v h.2.2⟩

theorem BFLBoundedWord_length_le (M : ℕ) (hM : 3≤M) {w : List LadderLetter}
    (h : BFLBoundedWord M w) : w.length≤3*M-1 := by
  rcases h.2.2 with ⟨_,hk⟩|⟨_,hk,_⟩|⟨_,hk,_⟩ <;> omega


theorem ladderStep_other_none (s t : LadderState) (c : LadderLetter)
    (h : ladderStep s c=some t) : t.other=none ↔ c=.escape := by
  cases c with
  | escape =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    simp [ladderAppend]
  | one =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    simp [ladderAppend]
  | zero =>
    simp only [ladderStep] at h
    split at h
    · cases he : s.other with
      | none => simp [he] at h
      | some x =>
        rw [he] at h
        change some (ladderAppend s (some x))=some t at h
        simp only [Option.some.injEq] at h
        subst t
        simp [ladderAppend]
    · simp at h

theorem ladderRun_snoc_other_none (s t : LadderState) (u : List LadderLetter) (c : LadderLetter)
    (h : ladderRun s (u++[c])=some t) : t.other=none ↔ c=.escape := by
  rw [ladderRun_append] at h
  cases hu : ladderRun s u with
  | none => simp [hu] at h
  | some z =>
    have hh : ladderStep z c=some t := by
      cases he : ladderStep z c with
      | none => simp [hu,ladderRun,he] at h
      | some a => simpa [hu,ladderRun,he] using h
    exact ladderStep_other_none z t c hh

theorem ladderWordAllowed_constructor (w : List LadderLetter) (h : LadderWordAllowed w) :
    ∃ t, ladderRun emptyLadder w=some t := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨emptyLadder,rfl⟩
  | append_singleton u c ih =>
    obtain ⟨s,hs⟩ := ih (ladderWordAllowed_prefix u [c] h)
    have hs' := (ladder_count_exponents s u hs).1
    rw [ladderRun_append,hs]
    suffices H : ∃ t, ladderStep s c=some t by
      obtain ⟨t,ht⟩ := H
      exact ⟨t,by simp [ladderRun,ht]⟩
    cases c with
    | escape => exact ⟨_,rfl⟩
    | one => exact ⟨_,rfl⟩
    | zero =>
      have hu : 2≤u.length := by
        by_contra hn
        exact h.1 ⟨u,[],by omega,by simp⟩
      have h3 : 3≤s.last := by omega
      cases ho : s.other with
      | some x =>
        refine ⟨ladderAppend s (some x),?_⟩
        simp [ladderStep,h3,ho]
      | none =>
        have hne : u≠[] := by
          intro he
          simp [he] at hu
        have hex := List.dropLast_append_getLast hne
        let last := u.getLast hne
        have hex' : u.dropLast++[last]=u := hex
        have hul : ladderRun emptyLadder (u.dropLast++[last])=some s := by rw [hex']; exact hs
        have hlast : last=.escape := (ladderRun_snoc_other_none emptyLadder s u.dropLast last hul).mp ho
        refine (h.2.2.1 ⟨u.dropLast,[],?_⟩).elim
        rw [←hex',hlast]
        simp [List.append_assoc]

end JSP960.RemovalTerminalLaw
