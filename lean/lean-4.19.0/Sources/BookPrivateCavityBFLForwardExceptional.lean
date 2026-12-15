import BookPrivateCavityBFLForwardFanCore
import BookPrivateCavityBFLForwardRun
import BookPrivateCavityBFLForwardRegular

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

def exceptionalSideLabel (b k : ℕ) (i : Fin (k+2)) : ℕ :=
  if i=0 then b+1 else b+2+i.1

def exceptionalForwardSideFan (b k : ℕ) : ForwardSideFan (k+1) where
  label := ⟨exceptionalSideLabel b k,fun i j h => by
    by_cases hi : i=0 <;> by_cases hj : j=0
    · exact hi.trans hj.symm
    · simp [exceptionalSideLabel,hi,hj] at h
      omega
    · simp [exceptionalSideLabel,hi,hj] at h
      omega
    · exact Fin.ext (by simpa [exceptionalSideLabel,hi,hj] using h)⟩
  hub := b+2
  left := b
  right := b+k+4
  hub_ne_left := by omega
  hub_ne_right := by omega
  left_ne_right := by omega
  free_ne_hub := fun i h => by
    change exceptionalSideLabel b k i = b+2 at h
    by_cases hi : i=0
    · simp [exceptionalSideLabel,hi] at h
    · have hh : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      simp [exceptionalSideLabel,hi] at h
  free_ne_left := fun i h => by
    change exceptionalSideLabel b k i = b at h
    unfold exceptionalSideLabel at h
    split at h <;> omega
  free_ne_right := fun i h => by
    change exceptionalSideLabel b k i = b+k+4 at h
    have hi := i.2
    unfold exceptionalSideLabel at h
    split at h <;> omega

theorem exceptionalForwardSide_mem_iff (b k : ℕ) (e : Edge) :
    e ∈ (exceptionalForwardSideFan b k).edges ↔
      (e.1=b+2 ∧ b+3 ≤ e.2 ∧ e.2 ≤ b+k+3) ∨
      e=(b+1,b+2) ∨ e=(b,b+1) ∨ e=(b+1,b+3) ∨
      (b+3 < e.2 ∧ e.2≤b+k+4 ∧ e.1=e.2-1) := by
  let P := exceptionalForwardSideFan b k
  have hSp (i : Fin (k+2)) : P.spoke i =
      if i=0 then (b+1,b+2) else (b+2,b+2+i.1) := by
    change edge (b+2) (exceptionalSideLabel b k i) = _
    by_cases hi : i=0
    · simp only [exceptionalSideLabel,if_pos hi]
      rw [edge_comm,edge_of_le (by omega)]
    · simp only [exceptionalSideLabel,if_neg hi]
      rw [edge_of_le (by omega)]
  have hIn (i : Fin (k+2)) : P.incoming i =
      if i=0 then (b,b+1) else if i.1=1 then (b+1,b+3) else (b+1+i.1,b+2+i.1) := by
    unfold ForwardSideFan.incoming ForwardSideFan.predecessor
    by_cases hi : i=0
    · simp only [if_pos hi]
      change edge b (exceptionalSideLabel b k i) = _
      simp only [exceptionalSideLabel,if_pos hi]
      rw [edge_of_le (by omega)]
    · simp only [if_neg hi]
      change edge (exceptionalSideLabel b k (fanPrevious i)) (exceptionalSideLabel b k i) = _
      simp only [exceptionalSideLabel,if_neg hi]
      by_cases hh : i.1=1
      · have hp : fanPrevious i=0 := Fin.ext (by change i.1-1=0; omega)
        rw [if_pos hp,if_pos hh,edge_of_le (by omega)]
        exact Prod.ext rfl (by omega)
      · have hpos : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        have hp : fanPrevious i ≠ 0 := fun h => by
          have h := congrArg Fin.val h
          change i.1-1=0 at h
          omega
        rw [if_neg hp,if_neg hh,edge_of_le (by change b+2+(i.1-1) ≤ b+2+i.1; omega)]
        apply Prod.ext
        · change b+2+(i.1-1) = b+1+i.1; omega
        · rfl
  have hEnd : P.final = (b+k+3,b+k+4) := by
    change edge (exceptionalSideLabel b k (Fin.last (k+1))) (b+k+4)=_
    have hh : (Fin.last (k+1)) ≠ 0 := fun h => by
      have h := congrArg Fin.val h
      change k+1=0 at h
      omega
    rw [exceptionalSideLabel,if_neg hh,edge_of_le (by change b+2+(k+1) ≤ b+k+4; omega)]
    exact Prod.ext (by change b+2+(k+1)=b+k+3; omega) rfl
  change e ∈ P.edges ↔ _
  constructor
  · intro he
    rcases Finset.mem_union.mp he with h | h
    · rcases Finset.mem_union.mp h with hs | hi
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
        by_cases hh : i=0
        · rw [hSp,if_pos hh]
          exact Or.inr (Or.inl rfl)
        · rw [hSp,if_neg hh]
          have hp : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hh (Fin.ext h))
          have hi := i.2
          left; simp only [Prod.fst,Prod.snd,true_and]
          omega
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
        by_cases hh : i=0
        · rw [hIn,if_pos hh]
          exact Or.inr (Or.inr (Or.inl rfl))
        · rw [hIn,if_neg hh]
          by_cases hi : i.1=1
          · rw [if_pos hi]
            exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · rw [if_neg hi]
            have hpos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hh (Fin.ext h))
            have hb := i.2
            right; right; right; right
            simp only [Prod.fst,Prod.snd]
            omega
    · obtain rfl := Finset.mem_singleton.mp h
      rw [hEnd]
      right; right; right; right
      simp only [Prod.fst,Prod.snd]
      omega
  · rintro (⟨h₁,h₂,h₃⟩ | rfl | rfl | rfl | ⟨h₁,h₂,h₃⟩)
    · let i : Fin (k+2) := ⟨e.2-(b+2),by omega⟩
      have hi : i ≠ 0 := fun h => by
        have hh := congrArg Fin.val h
        change e.2-(b+2)=0 at hh
        omega
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by
        rw [hSp,if_neg hi]
        exact Prod.ext h₁.symm (by dsimp [i]; omega)⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by rw [hSp,if_pos rfl]⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by rw [hIn,if_pos rfl]⟩
    · let i : Fin (k+2) := ⟨1,by omega⟩
      have hi : i ≠ 0 := fun h => by have hh := congrArg Fin.val h; simp [i] at hh
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [hIn,if_neg hi,if_pos rfl]⟩
    · by_cases hz : e.2=b+k+4
      · apply Finset.mem_union_right
        exact Finset.mem_singleton.mpr ((show e = (b+k+3,b+k+4) from Prod.ext (by omega) hz).trans hEnd.symm)
      · let i : Fin (k+2) := ⟨e.2-(b+2),by omega⟩
        have hi : i ≠ 0 := fun h => by have hh := congrArg Fin.val h; simp [i] at hh; omega
        have hOne : i.1 ≠ 1 := by dsimp [i]; omega
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by
          rw [hIn,if_neg hi,if_neg hOne]
          exact Prod.ext (by dsimp [i]; omega) (by dsimp [i]; omega)⟩

theorem exceptionalForwardSide_actual_core
    (s t : LadderState) (k : ℕ) (hs : LadderGood s)
    (hr : ladderRun s (.escape :: .one :: .one :: .one :: List.replicate k .zero) = some t) :
    let b := s.last
    let I := Finset.range (b+1) ∪ {b+2,b+k+4}
    forwardCoreTests t I = (exceptionalForwardSideFan b k).edges := by
  let b := s.last
  let I : Finset ℕ := Finset.range (b+1) ∪ {b+2,b+k+4}
  let u := ladderAppend s none
  let v := ladderAppend u (some b)
  let w := ladderAppend v (some (b+1))
  have hu : ladderStep s .escape = some u := rfl
  have hv : ladderStep u .one = some v := rfl
  have hw : ladderStep v .one = some w := rfl
  have hU := (ladderStep_good_count s u .escape hs hu).1
  have hV := (ladderStep_good_count u v .one hU hv).1
  have hW := (ladderStep_good_count v w .one hV hw).1
  have hwl : w.last=b+3 := rfl
  have hRest : ladderRun w (.one :: List.replicate k .zero) = some t := by
    simpa only [ladderRun,hu,hv,hw,Option.some_bind] using hr
  obtain ⟨ht,H⟩ := ladder_one_zero_tail_edges w t k hW (by rw [hwl]; omega) hRest
  have hI (x : ℕ) : x ∈ I ↔ x≤b ∨ x=b+2 ∨ x=b+k+4 := by simp [I,Nat.lt_succ_iff,or_comm,or_left_comm,or_assoc]
  have hOld (e : Edge) : e∈w.edges ↔ e=(b+1,b+3) ∨ e=(b+2,b+3) ∨
      e=(b,b+2) ∨ e=(b+1,b+2) ∨ e=(b,b+1) ∨ e∈s.edges := by
    change e∈insert (b+1,b+3) (insert (b+2,b+3) (insert (b,b+2)
      (insert (b+1,b+2) (insert (b,b+1) s.edges)))) ↔ _
    simp only [Finset.mem_insert]
  ext e
  rw [exceptionalForwardSide_mem_iff]
  change e ∈ forwardCoreTests t I ↔ _
  rw [forwardCoreTests,Finset.mem_filter,H e,hOld e,hI,hI,hwl]
  constructor
  · rintro ⟨h | ⟨h₁,h₂,h₃⟩,hNR⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl | he
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · left; simp only [Prod.fst,Prod.snd,true_and]; omega
      · exfalso; apply hNR; simp
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · have hh := hs.2.1 e he
        exact (hNR ⟨Or.inl (hh.1.le.trans hh.2),Or.inl hh.2⟩).elim
    · rcases h₃ with ha | ha
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁,by omega,ha⟩)))
      · exact Or.inl ⟨by omega,by omega,by omega⟩
  · rintro (⟨h₁,h₂,h₃⟩ | rfl | rfl | rfl | ⟨h₁,h₂,h₃⟩)
    · refine ⟨?_,by omega⟩
      by_cases heq : e.2=b+3
      · exact Or.inl (Or.inr (Or.inl (Prod.ext h₁ heq)))
      · exact Or.inr ⟨by omega,by omega,Or.inr (by omega)⟩
    · refine ⟨Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),?_⟩
      simp only [Prod.fst,Prod.snd]
      omega
    · refine ⟨Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),?_⟩
      simp only [Prod.fst,Prod.snd]
      omega
    · refine ⟨Or.inl (Or.inl rfl),?_⟩
      simp only [Prod.fst,Prod.snd]
      omega
    · exact ⟨Or.inr ⟨h₁,by omega,Or.inl h₃⟩,by omega⟩

end JSP960.BookPrivateCavity

