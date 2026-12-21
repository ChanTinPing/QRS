module

public import BookPrivateCavityBFLForwardSideFullCore
public import BookPrivateCavityBFLForwardSideComplete
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

theorem bfl_forward_side_chart_from_fanBlock (M : ℕ) (hM : 3≤M)
    (p : List LadderLetter) (t : LadderState) (hp : p≠[])
    (hAllowed : LadderWordAllowed p) (hOne : escapeCount p ≤ 1)
    (hLast : p.getLast? ≠ some .escape)
    (hRun : ladderRun emptyLadder (p++fanBlock p (M-1)) = some t) :
    ∃ (k : ℕ) (F : ForwardSideFan k) (I : Finset ℕ),
      0∈I ∧ 1∈I ∧ k+1=M-1 ∧ forwardCoreTests t I = F.edges ∧ F.RootCompatible I ∧
        I ∪ (Finset.univ : Finset (Fin (k+1))).image F.label = Finset.range (t.last+1) := by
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
    refine ⟨M-3+1,exceptionalForwardSideFan s.last (M-3),_,
      Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)),
      Finset.mem_union_left _ (Finset.mem_range.mpr (by have H := hsg.1; omega)),
      by omega,exceptionalForwardSide_actual_core s t (M-3) hsg hRun',
      exceptionalForwardSide_roots_compatible _ _,?_⟩
    have hP := exceptionalForwardSide_labels_partition s.last (M-3)
    have hLen := (ladderRun_good_count _ _ _ hsg hRun').2.1
    simp only [List.length_cons,List.length_replicate] at hLen
    rw [show t.last+1=s.last+(M-3)+5 by omega]
    exact hP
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
    refine ⟨M-2,regularForwardSideFan s.last ℓ (M-2) hb hStrict,_,
      Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)),
      Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)),
      by omega,regularForwardSide_actual_core p s t (M-2) ℓ hs hp hStrict hℓ hRun',
      regularForwardSide_roots_compatible _ _ _ hb hStrict,?_⟩
    have hP := regularForwardSide_labels_partition s.last ℓ (M-2) hb hStrict
    have hsg := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hs).1
    have hLen := (ladderRun_good_count _ _ _ hsg hRun').2.1
    simp only [List.length_cons,List.length_replicate] at hLen
    rw [show t.last+1=s.last+(M-2)+2 by omega]
    exact hP


end JSP960.BookPrivateCavity


