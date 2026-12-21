module

public import TrueFourCycleEffectiveSignedResourceProxyTetraWinnerLiteral
public import TrueFourCycleEffectiveSignedResourceProxyTetraWinnerInnerMarks
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
noncomputable section

/-- Conditional literal eligible winner mass with the focal seed already
sealed, averaged over independent uniform rival marks and then the
focal mark up to its own horizon. The right side is the exact scalar
winner integral, not a product-of-rivals approximation. -/
theorem effective_tetra_literal_winner_integral
    (P₁ P₂ S T P₀ : Measure ℝ)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure S]
    [IsProbabilityMeasure T] [IsProbabilityMeasure P₀]
    (hS : Continuous (offLifetimeTail S)) (hT : Continuous (offLifetimeTail T))
    (hP₀ : Continuous (offLifetimeTail P₀))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let μ := (P₁.prod P₂).prod (S.prod (T.prod P₀))
    let P := offLifetimeTail P₀
    let R := offLifetimeTail S
    let W := offLifetimeTail T
    (∫ x in (0:ℝ)..t,∫ y in (0:ℝ)..1,∫ z in (0:ℝ)..1,
      μ.real (effectiveTetraLiteralWinner x y z)) =
    ∫ x in (0:ℝ)..t,(offLifetimeTail P₁ x*offLifetimeTail P₂ x)*
      (1-effectiveProxyTetraRival1 P R x-effectiveProxyTetraRival1 P W x+
        effectiveProxyTetraRival2 P R W x) := by
  intro μ P R W
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht.1] at hx
  simp_rw [show ∀ y z,μ.real (effectiveTetraLiteralWinner x y z)=_ from
    effective_tetra_literal_winner_probability P₁ P₂ S T P₀ x]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [effective_proxy_tetra_winner_inner_marks P R W hP₀ hS hT ⟨hx.1,hx.2.trans ht.2⟩]

#print axioms effective_tetra_literal_winner_integral
end
end JSP960.TrueFourCycle

