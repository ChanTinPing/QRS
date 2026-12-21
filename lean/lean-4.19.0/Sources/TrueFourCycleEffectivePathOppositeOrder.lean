module

public import TrueFourCycleEffectivePathReadout
@[expose] public section

/-! Two adjacent factors appearing in the two opposite queries use the
same clocks with opposite strict orders. Thus joint monomials are
literally zero as soon as two factor positions overlap. The product of
marginal monomials must *not* be dropped in that sector. -/
namespace JSP960.TrueFourCycle
noncomputable section

private theorem path_probe_nonzero_head_lt {k : ℕ} {s : EffectivePathStep}
    {ls : List EffectivePathStep} {cut : ℝ}
    (h : effectivePathProbe (k+1) (s::ls) cut ≠ 0) : s.mark < cut := by
  have ha : pathBoolWeight (s.eligible cut) ≠ 0 :=
    fun h0 => h (by rw [effectivePathProbe,h0,zero_mul])
  by_contra! hb
  have hf : s.eligible cut = false := by simp [EffectivePathStep.eligible,not_lt.mpr hb]
  exact ha (by simp [hf,pathBoolWeight])

theorem path_probe_nonzero_adjacent {k : ℕ} {ls : List EffectivePathStep} {cut : ℝ}
    (h : effectivePathProbe k ls cut ≠ 0) (i : ℕ)
    (hi : i+1 < k) (hl : i+1 < ls.length) :
    ls[i+1].mark < (ls[i]'(by omega)).mark := by
  induction i generalizing k ls cut with
  | zero =>
      rcases k with _ | k
      · omega
      rcases k with _ | k
      · omega
      cases ls with
      | nil => simp at hl
      | cons a rs =>
          cases rs with
          | nil => simp at hl
          | cons b rs =>
              have h' : effectivePathProbe (k+1) (b::rs) a.mark ≠ 0 := by
                intro h0
                apply h
                change pathBoolWeight (a.eligible cut)*effectivePathProbe (k+1) (b::rs) a.mark = 0
                rw [h0,mul_zero]
              exact path_probe_nonzero_head_lt h'
  | succ i ih =>
      rcases k with _ | k
      · omega
      cases ls with
      | nil => simp at hl
      | cons a rs =>
          have h' : effectivePathProbe k rs a.mark ≠ 0 := by
            intro h0
            apply h
            simp only [effectivePathProbe,h0,mul_zero]
          have hr : i+1 < rs.length := by
            simp only [List.length_cons] at hl
            omega
          exact ih h' (by omega) hr

theorem effective_joint_term_zero_two_shared_factors {L k l : ℕ}
    (hk : k ≤ L) (hl : l ≤ L) (hOverlap : L+2 ≤ k+l)
    (s t : ℝ) (x : EffectivePathKey → ℝ) :
    effectiveLeftTerm L k s x * effectiveRightTerm L l t x = 0 := by
  by_contra hn
  let P := SeparatedEffectivePath.ofTape L x
  have hleft : effectivePathProbe k P.leftSteps s ≠ 0 := by
    intro hz
    apply hn
    simp only [effectiveLeftTerm,P,hz,mul_zero,zero_mul]
  have hright : effectivePathProbe l P.rightSteps t ≠ 0 := by
    intro hz
    apply hn
    simp only [effectiveRightTerm,P,hz,mul_zero]
  let j := L-l
  let v := L-(j+2)
  have hj : j+1 < k := by dsimp [j]; omega
  have hv : v+1 < l := by dsimp [v,j]; omega
  have hleft' := path_probe_nonzero_adjacent hleft j hj
    (by simpa [SeparatedEffectivePath.leftSteps] using hj.trans_le hk)
  have hright' := path_probe_nonzero_adjacent hright v hv
    (by simpa [SeparatedEffectivePath.rightSteps] using hv.trans_le hl)
  simp only [SeparatedEffectivePath.leftSteps,List.getElem_ofFn,P,
    SeparatedEffectivePath.ofTape] at hleft'
  simp only [SeparatedEffectivePath.rightSteps,List.getElem_ofFn,P,
    SeparatedEffectivePath.ofTape,Fin.val_rev] at hright'
  have h₁ : L-(v+1+1)=j := by dsimp [v,j]; omega
  have h₂ : L-(v+1)=j+1 := by dsimp [v,j]; omega
  rw [h₁,h₂] at hright'
  exact (lt_asymm hleft' hright').elim

end
end JSP960.TrueFourCycle
