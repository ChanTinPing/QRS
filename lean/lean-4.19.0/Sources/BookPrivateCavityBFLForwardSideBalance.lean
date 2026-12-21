module

public import BookPrivateCavityBFLForwardWord
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

def ForwardSideFan.RootCompatible {k : ℕ} (F : ForwardSideFan k) (I : Finset ℕ) : Prop :=
  F.hub ∈ I ∧ F.left ∈ I ∧ F.right ∈ I ∧ ∀ i, F.label i ∉ I

theorem ForwardSideFan.edge_endpoints {k : ℕ} (F : ForwardSideFan k) (e : Edge)
    (he : e ∈ F.edges) :
    e.1 ∈ F.vertices Finset.univ ∧ e.2 ∈ F.vertices Finset.univ := by
  have hMem (i : Fin (k+1)) : F.label i ∈ F.vertices Finset.univ :=
    F.label_mem_vertices.mpr (Finset.mem_univ _)
  rcases Finset.mem_union.mp he with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (edge_endpoints_mem _).mpr ⟨by simp [ForwardSideFan.vertices],hMem i⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      refine (edge_endpoints_mem _).mpr ⟨?_,hMem i⟩
      unfold ForwardSideFan.predecessor
      split
      · simp [ForwardSideFan.vertices]
      · exact hMem _
  · obtain rfl := Finset.mem_singleton.mp h
    exact (edge_endpoints_mem _).mpr ⟨hMem _,by simp [ForwardSideFan.vertices]⟩

theorem ForwardSideFan.filtered_with_actual_roots {k : ℕ}
    (F : ForwardSideFan k) (I : Finset ℕ) (hI : F.RootCompatible I)
    (A : Finset (Fin (k+1))) :
    F.edges.filter (fun e => e.1 ∈ I ∪ A.image F.label ∧
      e.2 ∈ I ∪ A.image F.label) = F.subEdges A := by
  classical
  have hAt (x : ℕ) (hx : x ∈ F.vertices Finset.univ) :
      x ∈ I ∪ A.image F.label ↔ x ∈ F.vertices A := by
    rw [ForwardSideFan.vertices] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hR : x ∈ I := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [hI.1,hI.2.1,hI.2.2.1]
      exact ⟨fun _ => Finset.mem_union_left _ hx,
        fun _ => Finset.mem_union_left _ hR⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_union,or_iff_right (hI.2.2.2 i),F.label_mem_vertices]
      constructor
      · intro h
        obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
        exact (F.label.injective he) ▸ hj
      · exact Finset.mem_image_of_mem F.label
  ext e
  simp only [ForwardSideFan.subEdges,Finset.mem_filter]
  constructor <;> rintro ⟨he,hf⟩ <;> refine ⟨he,?_⟩
  · exact ⟨(hAt _ (F.edge_endpoints _ he).1).mp hf.1,
      (hAt _ (F.edge_endpoints _ he).2).mp hf.2⟩
  · exact ⟨(hAt _ (F.edge_endpoints _ he).1).mpr hf.1,
      (hAt _ (F.edge_endpoints _ he).2).mpr hf.2⟩

theorem ForwardSideFan.actual_rooted_strict_balance {k : ℕ}
    (F : ForwardSideFan k) (I : Finset ℕ) (hI : F.RootCompatible I)
    (A : Finset (Fin (k+1))) (hne : A.Nonempty) (hProper : A ≠ Finset.univ) :
    (F.edges.filter (fun e => e.1 ∈ I ∪ A.image F.label ∧
        e.2 ∈ I ∪ A.image F.label)).card*(k+1) < F.edges.card*A.card := by
  rw [F.filtered_with_actual_roots I hI A]
  exact F.strict_balance A hne hProper

theorem regularForwardSide_roots_compatible (b ℓ k : ℕ) (hb : 2 ≤ b) (hℓ : ℓ < b-1) :
    (regularForwardSideFan b ℓ k hb hℓ).RootCompatible (Finset.range b ∪ {b+k+1}) := by
  unfold ForwardSideFan.RootCompatible
  simp only [regularForwardSideFan,Finset.mem_union,Finset.mem_range,Finset.mem_singleton]
  refine ⟨Or.inl (by omega),Or.inl (by omega),Or.inr trivial,?_⟩
  intro i h
  have hi := i.2
  rcases h with h | h
  · change b+i.val < b at h
    omega
  · change b+i.val = b+k+1 at h
    omega

theorem exceptionalForwardSide_roots_compatible (b k : ℕ) :
    (exceptionalForwardSideFan b k).RootCompatible (Finset.range (b+1) ∪ {b+2,b+k+4}) := by
  unfold ForwardSideFan.RootCompatible
  simp only [exceptionalForwardSideFan,Finset.mem_union,Finset.mem_range,Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨Or.inr (Or.inl trivial),Or.inl (by omega),Or.inr (Or.inr trivial),?_⟩
  intro i h
  have hi := i.2
  change exceptionalSideLabel b k i < b+1 ∨ exceptionalSideLabel b k i=b+2 ∨
    exceptionalSideLabel b k i=b+k+4 at h
  by_cases he : i=0
  · simp [exceptionalSideLabel,he] at h
    omega
  · have hp : 0 < i.val := Nat.pos_of_ne_zero (fun h => he (Fin.ext h))
    simp only [exceptionalSideLabel,he,ite_false] at h
    rcases h with h | h | h <;> omega

theorem bfl_forward_side_strict_from_fanBlock (M : ℕ) (hM : 3≤M)
    (p : List LadderLetter) (t : LadderState) (hp : p≠[])
    (hAllowed : LadderWordAllowed p) (hOne : escapeCount p ≤ 1)
    (hLast : p.getLast? ≠ some .escape)
    (hRun : ladderRun emptyLadder (p++fanBlock p (M-1)) = some t) :
    ∃ (k : ℕ) (F : ForwardSideFan k) (I : Finset ℕ),
      k+1=M-1 ∧ forwardCoreTests t I = F.edges ∧ F.RootCompatible I := by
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
      by omega,exceptionalForwardSide_actual_core s t (M-3) hsg hRun',
      exceptionalForwardSide_roots_compatible _ _⟩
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
      by omega,regularForwardSide_actual_core p s t (M-2) ℓ hs hp hStrict hℓ hRun',
      regularForwardSide_roots_compatible _ _ _ hb hStrict⟩


end JSP960.BookPrivateCavity

