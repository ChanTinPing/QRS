module

public import TrueFourCycleEffectiveProxySignedCycleOneSided
public import TrueFourCyclePrefixSignedGradientCentered
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix
open scoped Classical BigOperators Matrix
noncomputable section

/-- Centering at the very same q adds at most the small dense q² term
to a square row, rather than charging full row mass of |X−q|. -/
theorem effective_proxy_centered_square_row {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) (q : ℝ) {R U : ℝ}
    (hM : ∀ a b,M a b∈Icc 0 U) (hU : 0≤U) (hR : ∀ a,∑ b,M a b≤R)
    (a : V) :
    effectiveProxyRowSquare (signedCenter M q a)≤2*U*R+2*(Fintype.card V:ℝ)*q^2 := by
  classical
  unfold effectiveProxyRowSquare
  calc
    _ ≤ ∑ b : V,(2*U*M a b+2*q^2) := by
      refine sum_le_sum fun b _=>?_
      have H := mul_le_mul_of_nonneg_right (hM a b).2 (hM a b).1
      by_cases hb : a=b
      · have hZ : signedCenter M q a b=M a b := by simp [signedCenter,hb]
        rw [hZ]
        nlinarith only [H,mul_nonneg hU (hM a b).1,sq_nonneg q]
      · have hZ : signedCenter M q a b=M a b-q := by simp [signedCenter,hb]
        rw [hZ]
        nlinarith only [H,sq_nonneg (M a b+q)]
    _ = (2*U)*(∑ b : V,M a b)+2*(Fintype.card V:ℝ)*q^2 := by
      simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (hR a) (by positivity)) _

/-- The difference of two centered fields uses the raw marginal delta
when q is common. Symmetry and zero diagonal survive that centering. -/
theorem effective_proxy_same_centered_difference {V : Type*} [Fintype V]
    (A B : Matrix V V ℝ) (q : ℝ) :
    Matrix.of (signedCenter A q)+(B-A)=Matrix.of (signedCenter B q) := by
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.of_apply,signedCenter]
  ring

#print axioms effective_proxy_centered_square_row
#print axioms effective_proxy_same_centered_difference
end
end JSP960.TrueFourCycle
