module

public import TrueFourCycleEffectiveMeetingTermFactorial
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Finset Set
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_proxy_phase_meeting_term_factorial
    (l r : Bool) (F G : ℝ→EffectiveEucEnd I) (C : Matrix I I ℝ)
    (hF : Continuous F) (hG : Continuous G)
    {a b t s U V H T S : ℝ} (ht : |t-a|≤T) (hs : |s-b|≤S)
    (hU : 0≤U) (hV : 0≤V)
    (hUF : ∀ x,‖F x‖≤U) (hVG : ∀ x,‖G x‖≤V)
    (hCore : ‖effectiveMatrixCLM (I:=I) C‖≤H) (p : ℕ×ℕ) (u v : I) :
    |(effectiveOperatorMatrix (orderedLinkDyson l a F (fun _=>1) p.1 t) * C *
      (effectiveOperatorMatrix (orderedLinkDyson r b G (fun _=>1) p.2 s))ᵀ) u v| ≤
      (Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H) *
      effectiveFactorialLengthWeight (U*T) (V*S) p := by
  let A := orderedLinkDyson l a F (fun _=>1) p.1 t
  let B := orderedLinkDyson r b G (fun _=>1) p.2 s
  let M := effectiveMatrixCLM (I:=I) C
  let w : ℝ := ‖(1 : EffectiveEucEnd I)‖
  have hw : 0≤w := norm_nonneg _
  have hH : 0≤H := (norm_nonneg _).trans hCore
  have hT : 0≤T := (abs_nonneg _).trans ht
  have hS : 0≤S := (abs_nonneg _).trans hs
  have bound (e : Bool) (K : ℝ→EffectiveEucEnd I) (hK : Continuous K)
      (z x c d : ℝ) (hc : 0≤c) (hComb : ∀ y, ‖K y‖≤c) (hx : |x-z|≤d) (i : ℕ) :
      ‖orderedLinkDyson e z K (fun _=>1) i x‖ ≤ w*((c*d)^i/(i.factorial:ℝ)) := by
    refine (effective_ordered_dyson_factorial e z K (fun _=>1) hK continuous_const
      hc hComb (fun _=>le_rfl) i x).trans ?_
    have hPow : |x-z|^i≤d^i := pow_le_pow_left₀ (abs_nonneg _) hx i
    rw [mul_pow,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    convert mul_le_mul_of_nonneg_left hPow (mul_nonneg hw (pow_nonneg hc i)) using 1
    ring
  have hA := bound l F hF a t U T hU hUF ht p.1
  have hB := bound r G hG b s V S hV hVG hs p.2
  change |(effectiveOperatorMatrix A * C * (effectiveOperatorMatrix B)ᵀ) u v| ≤ _
  rw [←effective_operator_matrix_clm C,←effective_operator_matrix_adjoint,
    ←effective_operator_matrix_mul,←effective_operator_matrix_mul]
  refine (effective_operator_entry_control _ _ _).trans ?_
  have hMul : ‖A*M*star B‖ ≤ (w*((U*T)^p.1/(p.1.factorial:ℝ)))*H*
      (w*((V*S)^p.2/(p.2.factorial:ℝ))) := by
    exact (norm_mul_le _ _).trans
      (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hA hCore (norm_nonneg _) (by positivity)))
        ((ContinuousLinearMap.adjoint.norm_map B).le.trans hB)
        (norm_nonneg _) (by positivity))
  refine (mul_le_mul_of_nonneg_left hMul (Real.sqrt_nonneg _)).trans ?_
  unfold effectiveFactorialLengthWeight w
  exact le_of_eq (by ring)

#print axioms effective_proxy_phase_meeting_term_factorial
end
end JSP960.TrueFourCycle
