module

public import TrueFourCycleEffectiveSignedResourceProxyTetraWinnerLiteralIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
noncomputable section

/-- Lifetime continuity is needed only below the sentinel. Outside
[0,1] the tails may jump, so the Fubini step uses any continuous
extension agreeing with the literal tails on this window. -/
theorem effective_tetra_literal_winner_window_integral
    (P₁ P₂ S T P₀ : Measure ℝ)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure S]
    [IsProbabilityMeasure T] [IsProbabilityMeasure P₀]
    (P R W : ℝ→ℝ) (hP : Continuous P) (hR : Continuous R) (hW : Continuous W)
    (hP₀ : EqOn P (offLifetimeTail P₀) (Icc 0 1))
    (hS : EqOn R (offLifetimeTail S) (Icc 0 1))
    (hT : EqOn W (offLifetimeTail T) (Icc 0 1))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let μ := (P₁.prod P₂).prod (S.prod (T.prod P₀))
    (∫ x in (0:ℝ)..t,∫ y in (0:ℝ)..1,∫ z in (0:ℝ)..1,
      μ.real (effectiveTetraLiteralWinner x y z)) =
    ∫ x in (0:ℝ)..t,(offLifetimeTail P₁ x*offLifetimeTail P₂ x)*
      (1-effectiveProxyTetraRival1 P R x-effectiveProxyTetraRival1 P W x+
        effectiveProxyTetraRival2 P R W x) := by
  intro μ
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht.1] at hx
  have hx' : x∈Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans ht.2⟩
  let G := fun y z=>1-(if y<x then R y*P y else 0)-(if z<x then W z*P z else 0)+
      (if y<x ∧ z<x then R y*W z*P (max y z) else 0)
  calc
    _ = ∫ y in (0:ℝ)..1,∫ z in (0:ℝ)..1,(offLifetimeTail P₁ x*offLifetimeTail P₂ x)*G y z := by
      apply intervalIntegral.integral_congr
      intro y hy
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hy hz
      change ((P₁.prod P₂).prod (S.prod (T.prod P₀))).real (effectiveTetraLiteralWinner x y z)=_
      rw [effective_tetra_literal_winner_probability]
      simp only [G,hS hy,hT hz,hP₀ hy,hP₀ hz,hP₀ ⟨le_max_of_le_left hy.1,max_le hy.2 hz.2⟩]
    _ = _ := by
      simp_rw [intervalIntegral.integral_const_mul]
      simp only [G,effective_proxy_tetra_winner_inner_marks P R W hP hR hW hx']

#print axioms effective_tetra_literal_winner_window_integral
end
end JSP960.TrueFourCycle

