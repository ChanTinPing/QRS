import BookPrivateCavityBFLForwardFanCore
import BookPrivateCavityBFLForwardRun

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

def regularForwardSideFan (b ℓ k : ℕ) (hb : 2 ≤ b) (hℓ : ℓ<b-1) : ForwardSideFan k where
  label := ⟨fun i => b+i.1,fun i j h => Fin.ext (by change b+i.1=b+j.1 at h; omega)⟩
  hub := b-1
  left := ℓ
  right := b+k+1
  hub_ne_left := by omega
  hub_ne_right := by omega
  left_ne_right := by omega
  free_ne_hub := fun i h => by change b+i.1=b-1 at h; omega
  free_ne_left := fun i h => by change b+i.1=ℓ at h; omega
  free_ne_right := fun i h => by change b+i.1=b+k+1 at h; have := i.2; omega

theorem regularForwardSide_mem_iff {b ℓ k : ℕ} (hb : 2 ≤ b) (hℓ : ℓ<b-1) (e : Edge) :
    e ∈ (regularForwardSideFan b ℓ k hb hℓ).edges ↔
      (e.1=b-1 ∧ b ≤ e.2 ∧ e.2 ≤ b+k) ∨ e=(ℓ,b) ∨
      (b < e.2 ∧ e.2≤b+k+1 ∧ e.1=e.2-1) := by
  let P := regularForwardSideFan b ℓ k hb hℓ
  have hSp (i : Fin (k+1)) : P.spoke i = (b-1,b+i.1) := by
    unfold ForwardSideFan.spoke
    change edge (b-1) (b+i.1) = _
    rw [edge_of_le (by omega)]
  have hIn (i : Fin (k+1)) : P.incoming i = if i=0 then (ℓ,b) else (b+i.1-1,b+i.1) := by
    unfold ForwardSideFan.incoming ForwardSideFan.predecessor
    by_cases hi : i=0
    · subst i
      simp only [if_true]
      change edge ℓ (b+0) = _
      rw [edge_of_le (by omega),Nat.add_zero]
    · simp only [if_neg hi]
      change edge (b+(i.1-1)) (b+i.1) = _
      rw [edge_of_le (by omega)]
      have hpos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      congr 1
      omega
  have hEnd : P.final = (b+k,b+k+1) := by
    unfold ForwardSideFan.final
    change edge (b+k) (b+k+1) = _
    rw [edge_of_le (by omega)]
  change e ∈ P.edges ↔ _
  constructor
  · intro he
    rcases Finset.mem_union.mp he with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        rw [hSp]
        left; simp only [Prod.fst,Prod.snd,true_and]
        have := i.2
        omega
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        by_cases hi : i=0
        · rw [hIn,if_pos hi]
          exact Or.inr (Or.inl rfl)
        · rw [hIn,if_neg hi]
          have hpos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
          have := i.2
          right; right; simp only [Prod.fst,Prod.snd]
          exact ⟨Nat.lt_add_of_pos_right hpos,Nat.add_le_add_left i.2.le b,True.intro⟩
    · obtain rfl := Finset.mem_singleton.mp h
      rw [hEnd]
      right; right; simp only [Prod.fst,Prod.snd]
      omega
  · rintro (⟨h₁,h₂,h₃⟩ | rfl | ⟨h₁,h₂,h₃⟩)
    · let i : Fin (k+1) := ⟨e.2-b,by omega⟩
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by
        rw [hSp]; exact Prod.ext h₁.symm (by dsimp [i]; omega)⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by rw [hIn,if_pos rfl]⟩
    · by_cases hz : e.2 = b+k+1
      · apply Finset.mem_union_right
        exact Finset.mem_singleton.mpr ((show e = (b+k,b+k+1) from Prod.ext (by omega) hz).trans hEnd.symm)
      · let i : Fin (k+1) := ⟨e.2-b,by omega⟩
        have hi : i ≠ 0 := fun h => by have hh := congrArg Fin.val h; dsimp [i] at hh; omega
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by
          rw [hIn,if_neg hi]; exact Prod.ext (by dsimp [i]; omega) (by dsimp [i]; omega)⟩

def forwardCoreTests (t : LadderState) (I : Finset ℕ) : Finset Edge :=
  t.edges.filter (fun e => ¬(e.1 ∈ I ∧ e.2 ∈ I))

/-- Exact regular side boundary core on the constructed ladder,
not merely a count for an abstract similarly shaped fan. -/
theorem regularForwardSide_actual_core
    (p : List LadderLetter) (s t : LadderState) (k ℓ : ℕ)
    (hp : ladderRun emptyLadder p = some s) (hpn : p ≠ [])
    (hℓ : ℓ < s.last-1) (hother : s.other = some ℓ)
    (hr : ladderRun s (.one :: List.replicate k .zero) = some t) :
    let b := s.last
    let I := Finset.range b ∪ {b+k+1}
    forwardCoreTests t I = (regularForwardSideFan b ℓ k
      (by have h := (ladder_count_exponents s p hp).1; have := List.length_pos_iff.mpr hpn; omega) hℓ).edges := by
  let b := s.last
  let I : Finset ℕ := Finset.range b ∪ {b+k+1}
  have hb : 2 ≤ b := by
    have h := (ladder_count_exponents s p hp).1
    have := List.length_pos_iff.mpr hpn
    change 2 ≤ s.last
    omega
  have hs := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hp).1
  obtain ⟨ht,H⟩ := ladder_one_zero_tail_edges s t k hs hb hr
  have hI (x : ℕ) : x ∈ I ↔ x < b ∨ x=b+k+1 := by simp [I]
  have hp' (x : ℕ) : (x,b) ∈ s.edges ↔ x=b-1 ∨ x=ℓ := by
    simpa [b,hother,eq_comm] using ladderRun_last_predecessors p s hp hpn x
  ext e
  rw [regularForwardSide_mem_iff hb hℓ]
  change e ∈ forwardCoreTests t I ↔ _
  rw [forwardCoreTests,Finset.mem_filter,H e,hI,hI]
  constructor
  · rintro ⟨hOld | ⟨hL,hR,hh⟩,hNR⟩
    · have ⟨ha,he⟩ := hs.2.1 e hOld
      change e.2 ≤ b at he
      have hEq : e.2=b := by omega
      have hin : (e.1,b) ∈ s.edges := by rw [← hEq]; exact hOld
      rcases (hp' _).mp hin with h | h
      · exact Or.inl ⟨h,by omega,by omega⟩
      · exact Or.inr (Or.inl (Prod.ext h hEq))
    · change b < e.2 at hL
      change e.2 ≤ b+k+1 at hR
      change e.1=e.2-1 ∨ e.1=b-1 at hh
      rcases hh with hh | hh
      · exact Or.inr (Or.inr ⟨hL,hR,hh⟩)
      · exact Or.inl ⟨hh,hL.le,by omega⟩
  · rintro (⟨h₁,h₂,h₃⟩ | rfl | ⟨h₁,h₂,h₃⟩)
    · refine ⟨?_,by omega⟩
      by_cases heq : e.2=b
      · left
        have he := (hp' e.1).mpr (Or.inl h₁)
        rw [← heq] at he
        exact he
      · right
        exact ⟨by omega,by omega,Or.inr h₁⟩
    · refine ⟨Or.inl ((hp' ℓ).mpr (Or.inr rfl)),?_⟩
      simp only [Prod.fst,Prod.snd]
      omega
    · refine ⟨Or.inr ⟨h₁,h₂,Or.inl h₃⟩,?_⟩
      omega

end JSP960.BookPrivateCavity

