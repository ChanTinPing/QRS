module

public import RemovalTerminalLawEarlyTrackingBFLRoleFanChart
public import BookPrivateCavityBFLForwardSideRoleInterface
public import BookPrivateCavityBFLForwardSideRoleWords
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity

theorem bflRole_run_split (s t : LadderState) (u v : List LadderLetter)
    (hr : ladderRun s (u++v)=some t) :
    ∃ p,ladderRun s u=some p ∧ ladderRun p v=some t := by
  rw [ladderRun_append] at hr
  cases h : ladderRun s u with
  | none => simp [h] at hr
  | some p => exact ⟨p,rfl,by simpa [h] using hr⟩

set_option maxHeartbeats 1300000 in
theorem bflRole_real_regular_fan_geometry (u : List LadderLetter) (c : LadderLetter)
    (k : ℕ) (s : LadderState)
    (hr : ladderRun emptyLadder (u++[c,.one]++List.replicate k .zero)=some s) :
    ∃ v,ladderRun emptyLadder u=some v ∧
      v.last=u.length+1 ∧ s.last=v.last+k+2 ∧
      ∀ t tail,ladderRun s tail=some t →
        BFLSideRoleGeometry (regularRoleProxy v) t (regularRoleRoots v.last k)
          (regularRoleTargetLabel v.last k) := by
  have hR : ladderRun emptyLadder (u++(c::.one::List.replicate k .zero))=some s := by
    simpa [List.append_assoc] using hr
  obtain ⟨v,hv,ht⟩ := bflRole_run_split emptyLadder s u _ hR
  have hGood := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hv).1
  have hV := (ladder_count_exponents v u hv).1
  have hS := (ladderRun_good_count _ _ _ hGood ht).2.1
  simp only [List.length_cons,List.length_replicate] at hS
  cases hStep : ladderStep v c with
  | none => simp [ladderRun,hStep] at ht
  | some q =>
    have hq : ladderRun q (.one::List.replicate k .zero)=some s := by simpa [ladderRun,hStep] using ht
    exact ⟨v,hv,by omega,by omega,fun t tail htail =>
      regular_side_role_geometry v q s t c k tail hGood hStep hq htail⟩

set_option maxHeartbeats 1200000 in
theorem bflRole_real_exceptional_fan_geometry (u : List LadderLetter)
    (k : ℕ) (s : LadderState)
    (hr : ladderRun emptyLadder (u++[.escape,.one,.one,.one]++List.replicate k .zero)=some s) :
    ∃ v,ladderRun emptyLadder u=some v ∧
      v.last=u.length+1 ∧ s.last=v.last+k+4 ∧
      ∀ t tail,ladderRun s tail=some t →
        BFLSideRoleGeometry (exceptionalRoleProxy v) t (exceptionalRoleRoots v.last k)
          (exceptionalRoleTargetLabel v.last k) := by
  have hR : ladderRun emptyLadder (u++(.escape::.one::.one::.one::List.replicate k .zero))=some s := by
    simpa [List.append_assoc] using hr
  obtain ⟨v,hv,ht⟩ := bflRole_run_split emptyLadder s u _ hR
  have hGood := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hv).1
  have hV := (ladder_count_exponents v u hv).1
  have hS := (ladderRun_good_count _ _ _ hGood ht).2.1
  simp only [List.length_cons,List.length_replicate] at hS
  exact ⟨v,hv,by omega,by omega,fun t tail htail =>
    exceptional_side_role_geometry v s t k tail hGood ht htail⟩

theorem bflRole_fan_exceptional_proxies_tracked (M : ℕ) (hM : 3≤M)
    (w p : List LadderLetter) (hW : BFLBoundedWord M w) (hmax : ¬bflOuterMaximal M w)
    (hMark : 3≤p.length ∧ p[p.length-3]?=some .escape)
    (hFan : w++[.zero]=p++fanBlock p M) :
    ∃ u, u.length+3=p.length ∧
      w=u++[.escape,.one,.one,.one]++List.replicate (M-3) .zero ∧
      BFLBoundedWord M (u++[.escape,.escape,.one]) ∧
      BFLBoundedWord M (u++[.escape,.escape]) := by
  obtain ⟨u,hlen,he,hShape⟩ := bflRole_fan_exceptional_chart M hM w p hW hmax hMark hFan
  let tail : List LadderLetter := [.one,.one,.one]++List.replicate (M-3) .zero
  have hW' : w=u++[.escape]++tail := by simp [hShape,tail,List.append_assoc]
  have hLen := congrArg List.length hShape
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate] at hLen
  have hC : w.length≤2*M-1 := by
    rcases hW.2.2 with ⟨h,_⟩|⟨_,h,_⟩|⟨h,_,_⟩
    · omega
    · have h' : w.length≠2*M := fun hh => hmax (Or.inr (Or.inl ⟨he,hh⟩))
      omega
    · omega
  have hCap : u.length+M+2≤2*M := by omega
  have HW := exceptional_side_proxy_words u tail hM (hW' ▸ hW) (hW' ▸ he) hCap
  exact ⟨u,hlen,hShape,HW⟩

theorem bflRole_fan_regular_proxies_tracked (M : ℕ) (hM : 3≤M)
    (w p : List LadderLetter) (hW : BFLBoundedWord M w) (hmax : ¬bflOuterMaximal M w)
    (hP : 0<p.length) (hMark : ¬(3≤p.length ∧ p[p.length-3]?=some .escape))
    (hFan : w++[.zero]=p++fanBlock p M)
    (hNotInitial : w[p.length-1]?≠some .escape) :
    ∃ u c, u.length+1=p.length ∧ c≠.escape ∧
      w=u++[c,.one]++List.replicate (M-2) .zero ∧
      BFLBoundedWord M (u++[.escape,.one]) ∧ BFLBoundedWord M (u++[.escape]) := by
  have hN := bflRole_fan_count_and_length M hM w p hW hmax hP hFan
  have hw := bflRole_fan_terminal_strip M hM w p hFan
  dsimp only at hw
  rw [ite_eq_right hMark] at hw
  cases p using List.reverseRecOn with
  | nil => simp at hP
  | append_singleton u c =>
    let tail : List LadderLetter := .one::List.replicate (M-2) .zero
    have hw' : w=u++[c]++tail := hw
    have hCt : u.length+M+1≤3*M-1-(M-1)*escapeCount w := by
      have hL := congrArg List.length hw'
      simp [tail] at hL
      rcases hW.2.2 with ⟨h0,hcap⟩|⟨h1,hcap,_⟩|⟨h2,_,_⟩
      · rw [h0,Nat.mul_zero,Nat.sub_zero]
        have h : w.length≠3*M-1 := fun e => hmax (Or.inl ⟨h0,e⟩)
        omega
      · rw [h1,Nat.mul_one]
        have h : w.length≠2*M := fun e => hmax (Or.inr (Or.inl ⟨h1,e⟩))
        omega
      · have h1 := hN.1
        omega
    have hC : c≠.escape := by
      intro hh
      subst c
      apply hNotInitial
      rw [hw',List.append_assoc]
      have H : (u++[LadderLetter.escape]).length-1=u.length := by simp
      rw [H,List.getElem?_append_right le_rfl]
      simp
    obtain ⟨ha,hb⟩ := regular_side_proxy_words u tail c hM (hw' ▸ hW)
      (hw' ▸ hN.1) hMark (hw' ▸ hCt)
    exact ⟨u,c,by simp,hC,by simpa [tail,List.append_assoc] using hw',ha,hb⟩

theorem bflRole_regular_proxies_run (u : List LadderLetter) (v : LadderState)
    (h : ladderRun emptyLadder u=some v) :
    ladderRun emptyLadder (u++[.escape])=some (regularRoleProxy v) ∧
    ladderRun emptyLadder (u++[.escape,.one])=
      some (ladderAppend (regularRoleProxy v) (some v.last)) := by
  rw [ladderRun_append,ladderRun_append,h]
  simp [regularRoleProxy,ladderRun,ladderStep,ladderAppend]

theorem bflRole_exceptional_proxies_run (u : List LadderLetter) (v : LadderState)
    (h : ladderRun emptyLadder u=some v) :
    ladderRun emptyLadder (u++[.escape,.escape])=some (exceptionalRoleProxy v) ∧
    ladderRun emptyLadder (u++[.escape,.escape,.one])=
      some (ladderAppend (exceptionalRoleProxy v) (some (v.last+1))) := by
  rw [ladderRun_append,ladderRun_append,h]
  simp [exceptionalRoleProxy,ladderRun,ladderStep,ladderAppend]

end JSP960.RemovalTerminalLaw
