module

public import RemovalTerminalLawEarlyTrackingBFLRoleFan
@[expose] public section

namespace JSP960.RemovalTerminalLaw

theorem bflRole_fan_no_escapes (k : ℕ) :
    escapeCount (.one::List.replicate k .zero)=0 := by
  induction k with
  | zero => simp [escapeCount]
  | succ k ih =>
    have hh : escapeCount (.one::List.replicate (k+1) .zero)
        = escapeCount ((.one::List.replicate k .zero)++[.zero]) := by
      rw [List.replicate_succ']; rfl
    rw [hh,escapeCount_append,ih]
    simp [escapeCount]

/-- Every nonmaximal terminal fan is eligible for the side proxy:
it uses at most one escape, and its precise length is the cutoff fan width. -/
theorem bflRole_fan_count_and_length (M : ℕ) (hM : 3≤M) (w p : List LadderLetter)
    (hW : BFLBoundedWord M w) (hmax : ¬bflOuterMaximal M w)
    (hP : 0<p.length) (hFan : w++[.zero]=p++fanBlock p M) :
    escapeCount w≤1 ∧
      w.length+1=p.length+(if 3≤p.length ∧ p[p.length-3]?=some .escape then M-1 else M) := by
  let k := if 3≤p.length ∧ p[p.length-3]?=some .escape then M-3 else M-2
  have h := bflRole_fan_terminal_strip M hM w p hFan
  change w=p++(.one::List.replicate k .zero) at h
  have hc : escapeCount w = escapeCount p := by rw [h,escapeCount_append,bflRole_fan_no_escapes,Nat.add_zero]
  have hLen : w.length=p.length+1+k := by rw [h]; simp; omega
  have hDiff : escapeCount p≤p.length := List.length_filter_le _ _
  refine ⟨?_,?_⟩
  · by_contra! hh
    have hC : escapeCount w=2 := by have := hW.1.2.1; omega
    have hMax' : w.length≤M := by
      rcases hW.2.2 with ⟨h₀,_⟩|⟨h₀,_,_⟩|⟨h₀,h₁,_⟩
      · omega
      · omega
      · have hne : w.length≠M+1 := fun q => hmax (Or.inr (Or.inr ⟨hC,q⟩))
        omega
    unfold k at hLen
    split at hLen <;> omega
  · unfold k at hLen
    split at hLen <;> split <;> simp_all <;> omega

end JSP960.RemovalTerminalLaw
