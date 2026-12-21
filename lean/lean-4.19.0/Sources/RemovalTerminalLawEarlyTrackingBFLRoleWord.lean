module

public import RemovalTerminalLawEarlyTrackingBFLRoleWeights
public import RemovalTerminalLawEarlyTrackingBFLWords
public import RemovalTerminalLawEarlyTrackingBFLOuterAll
@[expose] public section

namespace JSP960.RemovalTerminalLaw

theorem bflRole_strip_final_letter {w l r : List LadderLetter} {c : LadderLetter}
    (h : w++[c]=l++r) : r=[] ∨ ∃ v, r=v++[c] ∧ w=l++v := by
  induction r using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton v d _ =>
    have hd : some c=some d := by
      simpa [List.append_assoc,List.getLast?_append] using congrArg List.getLast? h
    have hc := Option.some.inj hd
    subst d
    exact Or.inr ⟨v,rfl,List.append_cancel_right (by simpa only [List.append_assoc] using h)⟩

theorem bflRole_contains_append_terminal
    {w B : List LadderLetter} {c : LadderLetter}
    (h : wordContains (w++[c]) B) : wordContains w B ∨ ∃ l,w++[c]=l++B := by
  obtain ⟨l,r,hr⟩ := h
  have H := bflRole_strip_final_letter (l:=l++B) hr
  rcases H with rfl|⟨v,_,hV⟩
  · exact Or.inr ⟨l,by simpa using hr⟩
  · exact Or.inl ⟨l,v,hV⟩

theorem bflRole_contains_append_wrong_terminal
    {w B : List LadderLetter} {c : LadderLetter} (hB : B≠[])
    (hB' : B.getLast?≠some c) (h : wordContains (w++[c]) B) :
    wordContains w B := by
  rcases bflRole_contains_append_terminal h with H|⟨l,hL⟩
  · exact H
  · exfalso
    apply hB'
    have hA := congrArg List.getLast? hL
    rw [List.getLast?_append_of_ne_nil l hB] at hA
    simpa using hA.symm

theorem bflRole_append_one_not_fan (M : ℕ) (hM : 3≤M)
    (w : List LadderLetter) (hW : ¬containsLadderFan w M) :
    ¬containsLadderFan (w++[.one]) M := by
  rintro ⟨p,r,hp,h⟩
  rcases bflRole_strip_final_letter (l:=p++fanBlock p M) h with rfl|⟨v,_,hv⟩
  · have hLast := congrArg List.getLast? h
    have hB : fanBlock p M ≠ [] := by simp [fanBlock]
    rw [List.append_nil,List.getLast?_append_of_ne_nil p hB] at hLast
    have hZ : fanBlock p M = [.one]++List.replicate
        (if 3≤p.length ∧ p[p.length-3]?=some .escape then M-2 else M-1) .zero := rfl
    have hN : (if 3≤p.length ∧ p[p.length-3]?=some .escape then M-2 else M-1) ≠ 0 := by split_ifs <;> omega
    have hNe : List.replicate (if 3≤p.length ∧ p[p.length-3]?=some .escape then M-2 else M-1) LadderLetter.zero ≠ [] := by simpa using hN
    rw [hZ,List.getLast?_append_of_ne_nil [.one] hNe,List.getLast?_replicate,ite_eq_right hN] at hLast
    simp at hLast
  · exact hW ⟨p,v,hp,hv⟩


theorem bflRole_append_non_escape_cap (M : ℕ) (w : List LadderLetter)
    (c : LadderLetter) (hc : c≠.escape) (hw : ladderLengthCap M w)
    (hmax : ¬bflOuterMaximal M w) : ladderLengthCap M (w++[c]) := by
  have hL : (w++[c]).length=w.length+1 := by simp
  have hE : escapeCount (w++[c])=escapeCount w := by rw [escapeCount_append]; simp [escapeCount,hc]
  have hlast : (w++[c]).getLast?≠some .escape := by simpa [List.getLast?_append] using hc
  unfold bflOuterMaximal at hmax
  rcases hw with ⟨h,h'⟩|⟨h,h',_⟩|⟨h,h',_⟩
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega,fun _ => hlast⟩)
  · exact Or.inr (Or.inr ⟨by omega,by omega,fun _ => hlast⟩)

theorem bflRole_append_one_word (M : ℕ) (hM : 3≤M)
    (w : List LadderLetter) (hW : BFLBoundedWord M w)
    (hmax : ¬bflOuterMaximal M w) : BFLBoundedWord M (w++[.one]) := by
  have hE : escapeCount (w++[.one])=escapeCount w := by rw [escapeCount_append]; simp [escapeCount]
  obtain ⟨⟨hZ,hC,h0,h10,h1e⟩,hF,hL⟩ := hW
  refine ⟨⟨?_,by omega,?_,?_,?_⟩,
    bflRole_append_one_not_fan M hM w hF,bflRole_append_non_escape_cap M w .one (by decide) hL hmax⟩
  · rintro ⟨p,r,hp,hr⟩
    rcases bflRole_strip_final_letter (l:=p++[.zero]) hr with rfl|⟨v,_,hv⟩
    · have h := congrArg List.getLast? hr
      simp [List.getLast?_append] at h
    · exact hZ ⟨p,v,hp,hv⟩
  · exact fun h => h0 (bflRole_contains_append_wrong_terminal (by decide) (by decide) h)
  · exact fun h => h10 (bflRole_contains_append_wrong_terminal (by decide) (by decide) h)
  · exact fun h => h1e (bflRole_contains_append_wrong_terminal (by decide) (by decide) h)

/-- Exact list-level conditions that keep an append-zero variable in the
tracker. The geometric classification only needs to rule out a new
terminal fan, not arbitrary forbidden internal factors again. -/
theorem bflRole_append_zero_word (M : ℕ)
    (w : List LadderLetter) (hw : 2≤w.length) (hW : BFLBoundedWord M w)
    (hmax : ¬bflOuterMaximal M w)
    (he : ∀ l,w≠l++[.escape]) (he1 : ∀ l,w≠l++[.escape,.one])
    (hfan : ∀ p,0<p.length → w++[.zero]≠p++fanBlock p M) :
    BFLBoundedWord M (w++[.zero]) := by
  have hE : escapeCount (w++[.zero])=escapeCount w := by rw [escapeCount_append]; simp [escapeCount]
  obtain ⟨⟨hZ,hC,h0,h10,h1e⟩,hF,hL⟩ := hW
  refine ⟨⟨?_,by omega,?_,?_,?_⟩,?_,
    bflRole_append_non_escape_cap M w .zero (by decide) hL hmax⟩
  · rintro ⟨p,r,hp,hr⟩
    rcases bflRole_strip_final_letter (l:=p++[.zero]) hr with rfl|⟨v,_,hv⟩
    · have h := congrArg List.length hr
      simp at h
      omega
    · exact hZ ⟨p,v,hp,hv⟩
  · intro H
    rcases bflRole_contains_append_terminal H with H|⟨l,h⟩
    · exact h0 H
    · apply he l
      exact List.append_cancel_right (by simpa [List.append_assoc] using h : w++[.zero]=(l++[.escape])++[.zero])
  · intro H
    rcases bflRole_contains_append_terminal H with H|⟨l,h⟩
    · exact h10 H
    · apply he1 l
      exact List.append_cancel_right (by simpa [List.append_assoc] using h : w++[.zero]=(l++[.escape,.one])++[.zero])
  · exact fun h => h1e (bflRole_contains_append_wrong_terminal (by decide) (by decide) h)
  · rintro ⟨p,r,hp,h⟩
    rcases bflRole_strip_final_letter (l:=p++fanBlock p M) h with rfl|⟨v,_,hv⟩
    · exact hfan p hp (by simpa using h)
    · exact hF ⟨p,v,hp,hv⟩

theorem bflRole_escape_tail_not_max (M : ℕ) (w : List LadderLetter)
    (hw : BFLBoundedWord M w) (he : w.getLast?=some .escape) :
    ¬bflOuterMaximal M w := by
  obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp he
  have hc : 1≤escapeCount w := by rw [hp,escapeCount_append]; simp [escapeCount]
  intro hg
  rcases hw.2.2 with ⟨hC,_⟩|⟨hC,hL,hTail⟩|⟨hC,hL,hTail⟩
  · omega
  · have hm : w.length=2*M := by rcases hg with H|H|H <;> omega
    exact hTail hm he
  · have hm : w.length=M+1 := by rcases hg with H|H|H <;> omega
    exact hTail hm he

theorem bflRole_initial_proxy_child_word (M : ℕ) (hM : 3≤M)
    (p : List LadderLetter) (hp : BFLBoundedWord M (p++[.escape])) :
    BFLBoundedWord M (p++[.escape,.one]) := by
  have ht : (p++[LadderLetter.escape]).getLast? = some .escape := by simp [List.getLast?_append]
  change BFLBoundedWord M (p ++ ([LadderLetter.escape] ++ [.one]))
  rw [←List.append_assoc]
  exact bflRole_append_one_word M hM (p++[.escape]) hp (bflRole_escape_tail_not_max M _ hp ht)

end JSP960.RemovalTerminalLaw
