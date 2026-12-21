module

public import RemovalTerminalLawEarlyTrackingBFLRoleClassify
@[expose] public section

namespace JSP960.RemovalTerminalLaw

theorem bflRole_fan_regular_chart (M : ℕ) (hM : 3≤M) (w p : List LadderLetter)
    (hP : 0<p.length) (hFan : w++[.zero]=p++fanBlock p M)
    (hMark : ¬(3≤p.length ∧ p[p.length-3]?=some .escape))
    (hNotInitial : w[p.length-1]?≠some .escape) :
    ∃ u c, u.length+1=p.length ∧ c≠.escape ∧
      w=u++[c,.one]++List.replicate (M-2) .zero := by
  have hF := bflRole_fan_terminal_strip M hM w p hFan
  dsimp only at hF
  rw [ite_eq_right hMark] at hF
  induction p using List.reverseRecOn with
  | nil => simp at hP
  | append_singleton u c _ =>
    refine ⟨u,c,by simp,?_,?_⟩
    · intro hc
      subst c
      apply hNotInitial
      rw [hF,List.append_assoc]
      have hL : (u++[LadderLetter.escape]).length-1=u.length := by simp
      rw [hL,List.getElem?_append_right le_rfl]
      simp
    · rw [hF]
      simp [List.append_assoc]

theorem bflRole_escape_three_from_end_split (p : List LadderLetter)
    (hP : 3≤p.length) (h : p[p.length-3]?=some .escape) :
    ∃ u a b,p=u++[.escape,a,b] ∧ u.length+3=p.length := by
  let i := p.length-3
  have hi : i<p.length := by omega
  let u := p.take i
  let v := p.drop (i+1)
  have hV : v.length=2 := by dsimp [v,i]; rw [List.length_drop]; omega
  obtain ⟨a,b,hv⟩ := List.length_eq_two.mp hV
  have hL : u.length=i := by dsimp [u]; rw [List.length_take,Nat.min_eq_left hi.le]
  have hE : p[i]=.escape := by
    change p[i]?=some .escape at h
    simpa [List.getElem?_eq_getElem hi] using h
  refine ⟨u,a,b,?_,by omega⟩
  have hh := List.take_append_drop (i+1) p
  rw [List.take_succ_eq_append_getElem hi,hE] at hh
  change u++[.escape]++v=p at hh
  rw [hv] at hh
  simpa [List.append_assoc] using hh.symm

/-- The exceptional source is precisely the shorter escape-prefix chart,
because a second escape is excluded and e0/e10 force the two ones. -/
theorem bflRole_fan_exceptional_chart (M : ℕ) (hM : 3≤M) (w p : List LadderLetter)
    (hW : BFLBoundedWord M w) (hmax : ¬bflOuterMaximal M w)
    (hMark : 3≤p.length ∧ p[p.length-3]?=some .escape)
    (hFan : w++[.zero]=p++fanBlock p M) :
    ∃ u, u.length+3=p.length ∧ escapeCount w=1 ∧
      w=u++[.escape,.one,.one,.one]++List.replicate (M-3) .zero := by
  obtain ⟨u,a,b,hu,hlen⟩ := bflRole_escape_three_from_end_split p hMark.1 hMark.2
  have hw := bflRole_fan_terminal_strip M hM w p hFan
  dsimp only at hw
  rw [ite_eq_left hMark] at hw
  have hW' : w=u++[.escape,a,b]++(.one::List.replicate (M-3) .zero) := by rw [hw,hu]
  have he := (bflRole_fan_count_and_length M hM w p hW hmax (by have := hMark.1; omega) hFan).1
  have hA : a≠.escape := by
    rintro rfl
    rw [hW',escapeCount_append,escapeCount_append,bflRole_fan_no_escapes] at he
    simp [escapeCount] at he
    omega
  have hB : b≠.escape := by
    rintro rfl
    rw [hW',escapeCount_append,escapeCount_append,bflRole_fan_no_escapes] at he
    cases a <;> simp [escapeCount] at he
  have ha : a=.one := by
    cases a
    · exact (hA rfl).elim
    · exfalso
      apply hW.1.2.2.1
      exact ⟨u,[b,.one]++List.replicate (M-3) .zero,by simp [hW',List.append_assoc]⟩
    · rfl
  have hb : b=.one := by
    cases b
    · exact (hB rfl).elim
    · exfalso
      apply hW.1.2.2.2.1
      exact ⟨u,.one::List.replicate (M-3) .zero,by simp [hW',ha,List.append_assoc]⟩
    · rfl
  have hc : escapeCount w=1 := by
    have H := hw
    rw [hu,ha,hb] at H
    rw [H,escapeCount_append,escapeCount_append,bflRole_fan_no_escapes,
      show escapeCount [.escape,.one,.one]=1 by decide,Nat.add_zero] at he ⊢
    omega
  refine ⟨u,hlen,hc,?_⟩
  rw [hW',ha,hb]
  simp [List.append_assoc]

end JSP960.RemovalTerminalLaw
