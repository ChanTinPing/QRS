module

public import RemovalTerminalLawEarlyTrackingBFLTwoEscape
@[expose] public section

namespace JSP960.RemovalTerminalLaw

def bflOuterMaximal (M : ℕ) (w : List LadderLetter) : Prop :=
  (escapeCount w=0 ∧ w.length=3*M-1) ∨
  (escapeCount w=1 ∧ w.length=2*M) ∨
  (escapeCount w=2 ∧ w.length=M+1)

theorem bfl_outer_backward_balanced (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w)
    (y : ℕ) (hy : (y,t.last)∈t.edges) (hye : w[y-1]?≠some .escape) :
    let U := bflOuterFree t.last y
    let E := bflOuterEdges t y
    ∀ C⊆U, U.card*(selectedInside (bflOuterRoots t.last y∪C) E).card≤E.card*C.card := by
  rcases hmax with ⟨hc,hlen⟩|⟨hc,hlen⟩|⟨hc,hlen⟩
  · have hno : .escape∉w := by
      intro hm
      have hmem : .escape∈w.filter (·=.escape) := List.mem_filter.mpr ⟨hm,by simp⟩
      unfold escapeCount at hc
      have hh := List.length_eq_zero_iff.mp hc
      simp [hh] at hmem
    have hz := (ladder_count_exponents t w ht).1
    have hY := (bfl_noescape_real_incoming M hM w t ht hB hno t.last (by omega) le_rfl y).mp hy
    exact bfl_noescape_outer_backward_balanced M hM w t ht hB hno hlen y hY
  · exact bfl_oneescape_outer_backward_balanced M hM w t ht hB hc hlen y hy hye
  · exact bfl_twoescape_outer_backward_balanced M hM w t ht hB hc hlen y hy hye

/-- Integer form of the at-least-n scaling at
p_M = n^(-1/2 + 1/M): no floating-point or real-power rounding. -/
theorem bfl_outer_backward_exponent (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w)
    (y : ℕ) (hy : (y,t.last)∈t.edges) :
    2*M+(M-2)*(bflOuterEdges t y).card ≤ 2*M*(bflOuterFree t.last y).card := by
  have hz := (ladder_count_exponents t w ht).1
  have hl : M+1≤w.length := by rcases hmax with H|H|H <;> omega
  have hIn := bfl_marked_incoming M hM w t ht hB t.last (by omega) le_rfl
  have hR : 2≤y ∧ y<t.last := by
    rcases hIn.1 y |>.mp hy with H|H
    · omega
    · obtain ⟨hh,H'⟩ := hIn.2.2 y H
      split at H' <;> omega
  let U := bflOuterFree t.last y
  let E := bflOuterEdges t y
  have hUC : U.card=w.length-2 := by
    change ((Finset.Ico 2 t.last).erase y).card=_
    rw [Finset.card_erase_of_mem (Finset.mem_Ico.mpr hR),Nat.card_Ico,hz]
    omega
  have hsub : E⊆t.edges.erase (y,t.last) := by
    intro ed hed
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hed
    have H : ed≠(y,t.last) := by
      intro hh
      change ed.1∈U ∨ ed.2∈U at h₂
      rw [hh] at h₂
      simp [U,bflOuterFree] at h₂
    exact Finset.mem_erase.mpr ⟨H,h₁⟩
  have hEC := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hy] at hEC
  have hcard := (ladder_count_exponents t w ht).2
  change t.edges.card+escapeCount w=2*w.length at hcard
  let k := M-2
  have hmk : M=k+2 := by omega
  change 2*M+k*E.card≤2*M*U.card
  have hk : 1≤k := by omega
  rcases hmax with ⟨hc,hlen⟩|⟨hc,hlen⟩|⟨hc,hlen⟩
  · have hU : U.card=3*k+3 := by omega
    have hE : E.card≤6*k+9 := by omega
    have hmul := Nat.mul_le_mul_left k hE
    rw [hmk,hU]
    nlinarith
  · have hU : U.card=2*k+2 := by omega
    have hE : E.card≤4*k+6 := by omega
    have hmul := Nat.mul_le_mul_left k hE
    rw [hmk,hU]
    nlinarith
  · have hU : U.card=k+1 := by omega
    have hE : E.card≤2*k+3 := by omega
    have hmul := Nat.mul_le_mul_left k hE
    rw [hmk,hU]
    nlinarith

end JSP960.RemovalTerminalLaw
