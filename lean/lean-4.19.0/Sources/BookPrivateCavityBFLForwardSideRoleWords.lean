module

public import BookPrivateCavityBFLForwardSideRoleInterface
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw

private theorem block_snoc (u l block tail : List LadderLetter) (x : LadderLetter)
    (h : u++[x]=l++block++tail) :
    (∃ t, u=l++block++t) ∨ (tail=[] ∧ (l++block).getLast?=some x) := by
  by_cases ht : tail=[]
  · right
    subst tail
    simp only [List.append_nil] at h
    exact ⟨rfl,h ▸ List.getLast?_concat⟩
  · left
    have hx : tail.getLast?=some x := by
      have H := congrArg List.getLast? h
      rwa [List.getLast?_concat,List.getLast?_append_of_ne_nil _ ht,eq_comm] at H
    obtain ⟨t,rfl⟩ := List.getLast?_eq_some_iff.mp hx
    exact ⟨t,List.append_cancel_right (by simpa only [List.append_assoc] using h)⟩

private theorem no_initial_zero_append (u : List LadderLetter) (x : LadderLetter)
    (hx : x≠LadderLetter.zero) (h : ¬initialZero u) : ¬initialZero (u++[x]) := by
  rintro ⟨l,r,hl,hr⟩
  rcases block_snoc u l [LadderLetter.zero] r x hr with ⟨t,ht⟩ | ⟨_,her⟩
  · exact h ⟨l,t,hl,ht⟩
  · simp [hx.symm] at her

private theorem no_block_append (u block : List LadderLetter) (x : LadderLetter)
    (hb : block≠[]) (hx : block.getLast?≠some x)
    (h : ¬wordContains u block) : ¬wordContains (u++[x]) block := by
  rintro ⟨l,r,hr⟩
  have hr' : u++[x]=l++block++r := by simpa only [List.append_assoc] using hr
  rcases block_snoc u l block r x hr' with ⟨t,ht⟩ | ⟨_,her⟩
  · exact h ⟨l,t,by simpa only [List.append_assoc] using ht⟩
  · rw [List.getLast?_append_of_ne_nil _ hb] at her
    exact hx her

private theorem fanBlock_long_last (p : List LadderLetter) {M : ℕ} (hM : 3≤M) :
    (fanBlock p M).getLast?=some LadderLetter.zero := by
  unfold fanBlock
  split
  · have h : M-2≠0 := by omega
    change ([LadderLetter.one]++List.replicate (M-2) LadderLetter.zero).getLast?=some LadderLetter.zero
    rw [List.getLast?_append,List.getLast?_replicate,ite_eq_right h]
    rfl
  · have h : M-1≠0 := by omega
    change ([LadderLetter.one]++List.replicate (M-1) LadderLetter.zero).getLast?=some LadderLetter.zero
    rw [List.getLast?_append,List.getLast?_replicate,ite_eq_right h]
    rfl

private theorem no_long_fan_append (u : List LadderLetter) (x : LadderLetter) (hx : x≠LadderLetter.zero)
    {M : ℕ} (hM : 3≤M) (h : ¬containsLadderFan u M) : ¬containsLadderFan (u++[x]) M := by
  rintro ⟨p,r,hpl,hr⟩
  rcases block_snoc u p (fanBlock p M) r x hr with ⟨t,ht⟩ | ⟨_,her⟩
  · exact h ⟨p,t,hpl,ht⟩
  · have hn : fanBlock p M≠[] := by unfold fanBlock; split <;> simp
    rw [List.getLast?_append_of_ne_nil _ hn,fanBlock_long_last p hM] at her
    exact hx (Option.some.inj her).symm

def endsEscapeOne (p : List LadderLetter) : Prop :=
  ∃ q, p=q++[LadderLetter.escape,LadderLetter.one]

private theorem no_escape_one_escape_append (p : List LadderLetter)
    (h : ¬wordContains p [LadderLetter.escape,LadderLetter.one,LadderLetter.escape])
    (hEnd : ¬endsEscapeOne p) : ¬wordContains (p++[LadderLetter.escape]) [LadderLetter.escape,LadderLetter.one,LadderLetter.escape] := by
  rintro ⟨l,r,hr⟩
  have hq : p++[LadderLetter.escape]=l++[LadderLetter.escape,LadderLetter.one,LadderLetter.escape]++r := by simpa only [List.append_assoc] using hr
  rcases block_snoc p l [LadderLetter.escape,LadderLetter.one,LadderLetter.escape] r LadderLetter.escape hq with ⟨t,ht⟩ | ⟨rfl,_⟩
  · exact h ⟨l,t,by simpa only [List.append_assoc] using ht⟩
  · apply hEnd
    refine ⟨l,List.append_cancel_right (bs:=[LadderLetter.escape]) ?_⟩
    simp only [List.append_nil] at hq
    rw [List.append_assoc]
    exact hq

/-- Both side proxy corrections stay within the tracked BFL family.  The
shortening preserves forbidden patterns; adding e,1 introduces no full fan.
The caller provides the role-derived length cap and absence of trailing e1. -/
theorem side_proxy_escape_one_word (p : List LadderLetter) {M : ℕ}
    (hM : 3≤M) (hp : BFLBoundedWord M p) (he : escapeCount p≤1)
    (hEnd : ¬endsEscapeOne p)
    (hlen₀ : escapeCount p=0 → p.length+2≤2*M)
    (hlen₁ : escapeCount p=1 → p.length+2≤M+1) :
    BFLBoundedWord M (p++[LadderLetter.escape,LadderLetter.one]) ∧ BFLBoundedWord M (p++[LadderLetter.escape]) := by
  let q := p++[LadderLetter.escape]
  have heq : q++[LadderLetter.one]=p++[LadderLetter.escape,LadderLetter.one] := by simp [q,List.append_assoc]
  have hC : escapeCount q=escapeCount p+1 := by
    simp [q,escapeCount]
  have hC' : escapeCount (q++[LadderLetter.one])=escapeCount p+1 := by
    rw [escapeCount_append,hC]
    simp [escapeCount]
  have hAq : LadderWordAllowed q :=
    ⟨no_initial_zero_append p LadderLetter.escape (by decide) hp.1.1,
      by omega,
      no_block_append p [LadderLetter.escape,LadderLetter.zero] LadderLetter.escape (by decide) (by decide) hp.1.2.2.1,
      no_block_append p [LadderLetter.escape,LadderLetter.one,LadderLetter.zero] LadderLetter.escape (by decide) (by decide) hp.1.2.2.2.1,
      no_escape_one_escape_append p hp.1.2.2.2.2 hEnd⟩
  have hAr : LadderWordAllowed (q++[LadderLetter.one]) :=
    ⟨no_initial_zero_append q LadderLetter.one (by decide) hAq.1,by omega,
      no_block_append q [LadderLetter.escape,LadderLetter.zero] LadderLetter.one (by decide) (by decide) hAq.2.2.1,
      no_block_append q [LadderLetter.escape,LadderLetter.one,LadderLetter.zero] LadderLetter.one (by decide) (by decide) hAq.2.2.2.1,
      no_block_append q [LadderLetter.escape,LadderLetter.one,LadderLetter.escape] LadderLetter.one (by decide) (by decide) hAq.2.2.2.2⟩
  have hf : ¬containsLadderFan (q++[LadderLetter.one]) M :=
    no_long_fan_append q LadderLetter.one (by decide) hM (no_long_fan_append p LadderLetter.escape (by decide) hM hp.2.1)
  have hr : BFLBoundedWord M (q++[LadderLetter.one]) := by
    refine ⟨hAr,hf,?_⟩
    have hL : (q++[LadderLetter.one]).length=p.length+2 := by simp [q]
    by_cases h : escapeCount p=0
    · refine Or.inr (Or.inl ⟨by omega,hL.symm ▸ hlen₀ h,?_⟩)
      simp
    · have hh : escapeCount p=1 := by omega
      refine Or.inr (Or.inr ⟨by omega,hL.symm ▸ hlen₁ hh,?_⟩)
      simp
  exact ⟨heq ▸ hr,BFLBoundedWord_prefix M hM q [LadderLetter.one] hr⟩

/-- For a regular fan the actual preceding word cannot end in e,1:
a further zero or escape is forbidden, while a further one would
identify exactly the exceptional marker. -/
theorem regular_prefix_not_ends_escape_one (p : List LadderLetter) (c : LadderLetter)
    (h : LadderWordAllowed (p++[c]))
    (hRegular : ¬(3≤(p++[c]).length ∧
      (p++[c])[(p++[c]).length-3]?=some LadderLetter.escape)) : ¬endsEscapeOne p := by
  rintro ⟨q,rfl⟩
  cases c
  · exact h.2.2.2.2 ⟨q,[],by simp [List.append_assoc]⟩
  · exact h.2.2.2.1 ⟨q,[],by simp [List.append_assoc]⟩
  · apply hRegular
    rw [show (q++[LadderLetter.escape,LadderLetter.one])++[LadderLetter.one]=
      q++[LadderLetter.escape,LadderLetter.one,LadderLetter.one] by simp [List.append_assoc]]
    have hL : (q++[LadderLetter.escape,LadderLetter.one,LadderLetter.one]).length=q.length+3 := by simp
    refine ⟨by omega,?_⟩
    rw [hL,Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl

/-- Standard BFL §5 side proxy: y=|p|+1, z=y+M. The strict old-role
cap forces the needed length of both shortened proxy words. -/
theorem regular_side_proxy_words (p tail : List LadderLetter) (c : LadderLetter) {M : ℕ}
    (hM : 3≤M) (hW : BFLBoundedWord M (p++[c]++tail))
    (he : escapeCount (p++[c]++tail)≤1)
    (hRegular : ¬(3≤(p++[c]).length ∧
      (p++[c])[(p++[c]).length-3]?=some LadderLetter.escape))
    (hCap : p.length+M+1≤3*M-1-(M-1)*escapeCount (p++[c]++tail)) :
    BFLBoundedWord M (p++[LadderLetter.escape,LadderLetter.one]) ∧
      BFLBoundedWord M (p++[LadderLetter.escape]) := by
  have hA := BFLBoundedWord_prefix M hM (p++[c]) tail hW
  have hp := BFLBoundedWord_prefix M hM p [c] hA
  have hCount : escapeCount (p++[c]++tail) = escapeCount p+escapeCount [c]+escapeCount tail := by
    simp only [escapeCount_append]
  refine side_proxy_escape_one_word p hM hp (by omega)
    (regular_prefix_not_ends_escape_one p c hA.1 hRegular) ?_ ?_
  · intro hp0
    have hC := Nat.sub_le (3*M-1) ((M-1)*escapeCount (p++[c]++tail))
    omega
  · intro hp1
    have hE : escapeCount (p++[c]++tail)=1 := by omega
    rw [hE,Nat.mul_one] at hCap
    omega

/-- Exceptional BFL §5 proxy: the actual initial retained part ends in
its unique escape, so appending e,1 yields two escapes and still meets
the two-escape cap because z=y+M−1≤2M. -/
theorem exceptional_side_proxy_words (p tail : List LadderLetter) {M : ℕ}
    (hM : 3≤M) (hW : BFLBoundedWord M (p++[LadderLetter.escape]++tail))
    (he : escapeCount (p++[LadderLetter.escape]++tail)=1)
    (hCap : p.length+M+2≤2*M) :
    BFLBoundedWord M (p++[LadderLetter.escape,LadderLetter.escape,LadderLetter.one]) ∧
      BFLBoundedWord M (p++[LadderLetter.escape,LadderLetter.escape]) := by
  let q := p++[LadderLetter.escape]
  have hq := BFLBoundedWord_prefix M hM q tail hW
  have hE : escapeCount q=1 := by
    have he' : escapeCount (q++tail)=escapeCount q+escapeCount tail := escapeCount_append _ _
    have he'' : escapeCount q=escapeCount p+1 := by simp [q,escapeCount]
    change escapeCount (q++tail)=1 at he
    omega
  have hEnd : ¬endsEscapeOne q := by
    rintro ⟨r,hr⟩
    have hh := congrArg List.getLast? hr
    simp [q,List.getLast?_append] at hh
  have hL : q.length+2≤M+1 := by simp [q]; omega
  simpa only [q,List.append_assoc,List.cons_append,List.nil_append] using
    side_proxy_escape_one_word q hM hq (by omega) hEnd (by omega) (fun _ => hL)

end JSP960.BookPrivateCavity

