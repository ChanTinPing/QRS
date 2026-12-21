module

public import TrueFourCycleEffectiveRelativeCoreAbsorption
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

/-- The stopped two-coordinate perturbation estimates close without any
stability premise on the modified, possibly directed, catalogue. -/
theorem effective_core_relative_stopped_absorption_distinct
    {x y B τ G H A : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hB : 0≤B) (hB8 : B≤1/8) (hxτ : x≤τ) (hτ : τ≤1)
    (hA : 0≤A)
    (hY : y≤B*(1+x+y))
    (hX : x≤A*(G+H*x+y+(x+y)^2))
    (hSmall : A*(H+2*τ)≤1/2) :
    y≤2*B*(1+x) ∧ x≤2*A*(G+8*B) := by
  have hY1 : y≤2*B*(1+x) := by
    have hY' := mul_le_mul_of_nonneg_right (show B≤1/2 by linarith) hy
    nlinarith only [hY,hY']
  have hx1 := hxτ.trans hτ
  have hY2 : y≤4*B := hY1.trans (by nlinarith only [mul_le_mul_of_nonneg_left hx1 hB])
  have hXsq : x^2≤τ*x := by nlinarith only [mul_le_mul_of_nonneg_right hxτ hx]
  have hYsq : 2*y^2≤y := by
    have hY3 : y≤1/2 := hY2.trans (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right hY3 hy]
  have hSq : (x+y)^2≤2*τ*x+y := by
    nlinarith only [sq_nonneg (x-y),hXsq,hYsq]
  have h := hX.trans (mul_le_mul_of_nonneg_left
    (show G+H*x+y+(x+y)^2 ≤ G+8*B+(H+2*τ)*x by linarith [hSq,hY2]) hA)
  have h2 : A*(G+8*B+(H+2*τ)*x)≤A*(G+8*B)+x/2 := by
    have hs := mul_le_mul_of_nonneg_right hSmall hx
    nlinarith only [hs]
  exact ⟨hY1,by linarith [h.trans h2]⟩

#print axioms effective_core_relative_stopped_absorption_distinct
end
end JSP960.TrueFourCycle

