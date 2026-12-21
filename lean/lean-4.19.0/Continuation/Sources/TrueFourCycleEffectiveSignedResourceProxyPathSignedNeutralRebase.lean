module

public import TrueFourCycleEffectiveSignedResourceProxyNeutralForcing
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset
open scoped BigOperators Classical
noncomputable section

/-- On the effective signed side, replace the seed-dependent omitted
multiplier by the same row survival used for the common operator.
The mismatch is paid against the *absolute* neutral roster, with
δ·exp(u) absorbed before the final equal-time bound. This makes no
claim about the true/raw marginal transfer. -/
theorem effective_proxy_signed_neutral_rebase_common_row {E T : Type*} [Fintype E]
    (row : E→Finset T) (Ψ C M : E→T→ℝ) (m : E→ℝ)
    {D u B K δ γ : ℝ} (hD : 0<D) (hδ : 0≤δ) (hK : 0≤K)
    (hm : ∀ e,0 < m e)
    (hErr : ∀ e q,q∈row e→|M e q/m e-1|≤δ)
    (hPhase : δ*Real.exp u≤γ)
    (hGrouped :
      (∑ e,|∑ q∈row e,(Real.exp (2*u)/D)*(Ψ e q/m e+C e q)|)≤B*Real.exp u)
    (hAbs : (∑ e,∑ q∈row e,|C e q|)≤K*D) :
    (∑ e,|∑ q∈row e,(Real.exp (2*u)/D)*((Ψ e q+M e q*C e q)/m e)|)≤
      (B+γ*K)*Real.exp u := by
  let b := Real.exp (2*u)/D
  have hb : 0≤b := by unfold b; positivity
  let F := fun e q=>b*(Ψ e q/m e+C e q)
  let R := fun e q=>(M e q/m e-1)*C e q
  have hDecomp (e : E) (q : T) :
      b*((Ψ e q+M e q*C e q)/m e)=F e q+b*R e q := by
    unfold F R
    field_simp [(hm e).ne']
    ring
  have hTerm (e : E) (q : T) (hq : q∈row e) : |b*R e q|≤(b*δ)*|C e q| := by
    unfold R
    rw [abs_mul,abs_of_nonneg hb,abs_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hErr e q hq) hb) (abs_nonneg _)
  have hRow (e : E) : |∑ q∈row e,b*((Ψ e q+M e q*C e q)/m e)|≤
      |∑ q∈row e,F e q|+(b*δ)*(∑ q∈row e,|C e q|) := by
    simp_rw [hDecomp]
    rw [sum_add_distrib]
    refine (abs_add_le _ _).trans (add_le_add_left ((abs_sum_le_sum_abs _ _).trans ?_) _)
    rw [mul_sum]
    exact sum_le_sum fun q hq=>hTerm e q hq
  calc
    _ ≤ ∑ e,(|∑ q∈row e,F e q|+(b*δ)*(∑ q∈row e,|C e q|)) := sum_le_sum fun e _=>hRow e
    _ ≤ B*Real.exp u+(b*δ)*(K*D) := by
      rw [sum_add_distrib,←mul_sum]
      exact add_le_add hGrouped (mul_le_mul_of_nonneg_left hAbs (mul_nonneg hb hδ))
    _ = B*Real.exp u+((δ*Real.exp u)*K)*Real.exp u := by
      unfold b
      rw [show 2*u=u+u by ring,Real.exp_add]
      field_simp [hD.ne']
      ring
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPhase hK) (Real.exp_nonneg u)
      nlinarith only [H]

#print axioms effective_proxy_signed_neutral_rebase_common_row
end
end JSP960.TrueFourCycle
