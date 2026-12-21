module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedErrorLengthFold
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCommonRawFold
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedRetainedTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section
variable {T : Type*} [Fintype T]

/-- The grouped common path, relative replacement, tetra, and
pre-rebase factorial discard are four separately paid quantities.
No triangle inequality is taken within the common path series. -/
theorem effective_proxy_signed_raw_ledger
    (X R C F : T→Fin 3→ℝ)
    {A B U V : ℝ}
    (hC : (∑ q,∑ i,|C q i|)≤A)
    (hR : (∑ q,∑ i,|R q i-C q i|)≤B)
    (hF : (∑ q,∑ i,|F q i|)≤U)
    (hX : (∑ q,∑ i,|X q i-(R q i+F q i)|)≤V) :
    (∑ q,∑ i,|X q i|)≤A+B+U+V := by
  have hPt (q i) : |X q i|≤|C q i|+|R q i-C q i|+|F q i|+|X q i-(R q i+F q i)| := by
    have h₁ : |R q i|≤|C q i|+|R q i-C q i| := by
      have H := abs_add_le (C q i) (R q i-C q i)
      rwa [show C q i+(R q i-C q i)=R q i by ring] at H
    have h₂ := (abs_add_le (R q i) (F q i)).trans (add_le_add_right h₁ _)
    have H := abs_add_le (R q i+F q i) (X q i-(R q i+F q i))
    rw [show R q i+F q i+(X q i-(R q i+F q i))=X q i by ring] at H
    exact H.trans (add_le_add_right h₂ _)
  calc
    _ ≤ ∑ q,∑ i,(|C q i|+|R q i-C q i|+|F q i|+|X q i-(R q i+F q i)|) :=
      sum_le_sum fun q _=>sum_le_sum fun i _=>hPt q i
    _ ≤ _ := by
      simp only [sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add hC hR) hF) hX

/-- At the actual physical cutoff, one can charge the high-power
cone remainder against DQ² or DQ simultaneously, so it does not
change the signed scale. -/
theorem effective_proxy_signed_raw_error_absorb
    {D q A B E F Z : ℝ}
    (hq : q∈Set.Icc 0 1) (hD : 0<D) (hLow : 1/3≤D*q^2)
    (hA : A≤E*D*q^2) (hB : B≤F*D*q)
    (hZ : 0≤Z) :
    (A+Z≤(E+3*Z)*D*q^2) ∧ (B+Z≤(F+3*Z)*D*q) := by
  have hQ : q^2≤q := by
    simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hq.2 hq.1
  have hLow' := hLow.trans (mul_le_mul_of_nonneg_left hQ hD.le)
  have h₀ := mul_le_mul_of_nonneg_right hLow (show 0≤3*Z by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hLow' (show 0≤3*Z by positivity)
  exact ⟨by nlinarith only [h₀,hA],by nlinarith only [h₁,hB]⟩

/-- The lower cutoff survival is strong enough for the uniform raw
remainder; this follows from the exact log-time endpoint, not a
new true-process degree assumption. -/
theorem effective_proxy_signed_residual_terminal_floor {D u : ℝ}
    (hD : 1≤D) (hu : u∈Set.Icc 0 (degreeGateNormHorizon D)) :
    (1:ℝ)/3≤D*(Real.exp (-u))^2 := by
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  have hH : Real.exp (2*u)≤1+2*D := by
    have H := Real.exp_le_exp.mpr (show 2*u≤2*degreeGateNormHorizon D by linarith [hu.2])
    rw [effective_proxy_phase_left_exp hD₀] at H
    exact H
  have hQ : (Real.exp (-u))^2=(Real.exp (2*u))⁻¹ := by
    rw [sq,←Real.exp_add,←Real.exp_neg]
    congr 1
    ring
  rw [hQ,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  linarith only [hH,hD]

#print axioms effective_proxy_signed_residual_terminal_floor
#print axioms effective_proxy_signed_raw_ledger
#print axioms effective_proxy_signed_raw_error_absorb
end
end JSP960.TrueFourCycle
