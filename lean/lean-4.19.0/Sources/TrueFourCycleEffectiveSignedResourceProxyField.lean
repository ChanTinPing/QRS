module

public import TrueFourCycleEffectiveSignedResourceProxyReadout
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Metric
open scoped Classical NNReal BigOperators
noncomputable section

variable {I T : Type*} [Fintype I] [Fintype T]

def effectiveProxyRHS (row : I→Finset T) (l r : I→T→I) (Ψ C : ℝ→I→T→ℝ)
    (O : I→T→ℝ) (t : ℝ) : EffectiveProxyState I T :=
  (fun e=>-(∑ q∈row e,(O e q*O (l e q) q*O (r e q) q+Ψ t e q+O e q*C t e q)),
    fun e q=>O (l e q) q*O (r e q) q)

def effectiveProxyClippedField (row : I→Finset T) (l r : I→T→I)
    (m : ℝ→I→ℝ) (J P K Ψ C : ℝ→I→T→ℝ) (ρ t : ℝ)
    (X : EffectiveProxyState I T) : EffectiveProxyState I T :=
  effectiveProxyRHS row l r Ψ C (effectiveProxyMovingOmitted m J P K ρ t X) t

theorem effective_proxy_bounded_abs_prod_diff {a b c d U L : ℝ}
    (hU : 0≤U) (hL : 0≤L) (hb : |b|≤U) (hc : |c|≤U)
    (ha : |a-c|≤L) (hd : |b-d|≤L) : |a*b-c*d|≤2*U*L := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  exact (add_le_add (mul_le_mul ha hb (abs_nonneg _) hL)
    (mul_le_mul hc hd (abs_nonneg _) hU)).trans_eq (by ring)

theorem effective_proxy_bounded_abs_triple_diff {a b c d e f U L : ℝ}
    (hU : 0≤U) (hL : 0≤L) (hb : |b|≤U) (hc : |c|≤U)
    (hd : |d|≤U) (he : |e|≤U)
    (h₁ : |a-d|≤L) (h₂ : |b-e|≤L) (h₃ : |c-f|≤L) :
    |a*b*c-d*e*f|≤3*U^2*L := by
  rw [show a*b*c-d*e*f=(a*b-d*e)*c+d*e*(c-f) by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  have H := mul_le_mul (effective_proxy_bounded_abs_prod_diff hU hL hb hd h₁ h₂) hc
    (abs_nonneg _) (by positivity)
  have H' := mul_le_mul (mul_le_mul hd he (abs_nonneg _) hU) h₃ (abs_nonneg _) (by positivity)
  exact (add_le_add H H').trans_eq (by ring)

theorem effective_proxy_rhs_cap (row : I→Finset T) (l r : I→T→I) (Ψ C : ℝ→I→T→ℝ)
    (O : I→T→ℝ) (t : ℝ) {U B : ℝ} (hU : 0≤U) (hB : 0≤B)
    (hO : ∀ e q,|O e q|≤U) (hΨ : ∀ e q,|Ψ t e q|≤B) (hC : ∀ e q,|C t e q|≤B) :
    ‖effectiveProxyRHS row l r Ψ C O t‖≤(Fintype.card T:ℝ)*(U^3+B+U*B)+U^2 := by
  let K := (Fintype.card T:ℝ)*(U^3+B+U*B)+U^2
  have hK : 0≤K := by unfold K; positivity
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hK).mpr
    intro e
    change |-(∑ q∈row e,(O e q*O (l e q) q*O (r e q) q+Ψ t e q+O e q*C t e q))|≤K
    rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h (q : T) : |O e q*O (l e q) q*O (r e q) q+Ψ t e q+O e q*C t e q|≤U^3+B+U*B := by
      have H : |O e q*O (l e q) q*O (r e q) q+Ψ t e q+O e q*C t e q| ≤
          |O e q*O (l e q) q*O (r e q) q| + B + |O e q| * |C t e q| := (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add_right (hΨ e q) _)) (abs_mul _ _).le)
      have h₁ : |O e q*O (l e q) q*O (r e q) q|≤U^3 := by
        simp only [abs_mul,pow_succ,pow_zero,one_mul]
        exact mul_le_mul (mul_le_mul (hO _ _) (hO _ _) (abs_nonneg _) hU) (hO _ _) (abs_nonneg _) (by positivity)
      exact H.trans (add_le_add (add_le_add_left h₁ _) (mul_le_mul (hO _ _) (hC _ _) (abs_nonneg _) hU))
    refine (sum_le_sum fun q _=>h q).trans ?_
    simp only [sum_const,nsmul_eq_mul,K]
    exact (mul_le_mul_of_nonneg_right (show ((row e).card:ℝ) ≤ (Fintype.card T:ℝ) by exact_mod_cast (row e).card_le_univ)
      (by positivity : 0≤U^3+B+U*B)).trans (le_add_of_nonneg_right (sq_nonneg _))
  · apply (pi_norm_le_iff_of_nonneg hK).mpr
    intro e
    apply (pi_norm_le_iff_of_nonneg hK).mpr
    intro q
    change |O (l e q) q*O (r e q) q|≤K
    rw [abs_mul]
    exact (mul_le_mul (hO _ _) (hO _ _) (abs_nonneg _) hU).trans
      (by unfold K; rw [pow_two]; linarith only [show (0:ℝ)≤(Fintype.card T:ℝ)*(U^3+B+U*B) by positivity])

set_option maxHeartbeats 4200000 in
theorem effective_proxy_rhs_lip (row : I→Finset T) (l r : I→T→I) (Ψ C : ℝ→I→T→ℝ)
    (O V : I→T→ℝ) (t : ℝ) {U B L : ℝ} (hU : 0≤U) (hB : 0≤B) (hL : 0≤L)
    (hO : ∀ e q,|O e q|≤U) (hV : ∀ e q,|V e q|≤U)
    (hC : ∀ e q,|C t e q|≤B) (hD : ∀ e q,|O e q-V e q|≤L) :
    ‖effectiveProxyRHS row l r Ψ C O t-effectiveProxyRHS row l r Ψ C V t‖≤
      ((Fintype.card T:ℝ)*(3*U^2+B)+2*U)*L := by
  let K := ((Fintype.card T:ℝ)*(3*U^2+B)+2*U)*L
  have hK : 0≤K := by unfold K; positivity
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hK).mpr
    intro e
    let F := fun q=>O e q*O (l e q) q*O (r e q) q+Ψ t e q+O e q*C t e q
    let G := fun q=>V e q*V (l e q) q*V (r e q) q+Ψ t e q+V e q*C t e q
    change |(-(∑ q∈row e,F q))-(-(∑ q∈row e,G q))|≤K
    rw [neg_sub_neg,←sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h (q : T) : |G q-F q|≤(3*U^2+B)*L := by
      rw [abs_sub_comm]
      unfold F G
      rw [show O e q*O (l e q) q*O (r e q) q+Ψ t e q+O e q*C t e q-
          (V e q*V (l e q) q*V (r e q) q+Ψ t e q+V e q*C t e q)=
          (O e q*O (l e q) q*O (r e q) q-V e q*V (l e q) q*V (r e q) q)+
            (O e q-V e q)*C t e q by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      exact (add_le_add (effective_proxy_bounded_abs_triple_diff hU hL (hO _ _) (hO _ _) (hV _ _) (hV _ _)
        (hD _ _) (hD _ _) (hD _ _)) (mul_le_mul (hD _ _) (hC _ _) (abs_nonneg _) hL)).trans_eq (by ring)
    refine (sum_le_sum fun q _=>h q).trans ?_
    simp only [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show ((row e).card:ℝ) ≤ (Fintype.card T:ℝ) by exact_mod_cast (row e).card_le_univ)
      (by positivity : 0≤(3*U^2+B)*L)).trans (by unfold K; nlinarith only [mul_nonneg hU hL])
  · apply (pi_norm_le_iff_of_nonneg hK).mpr
    intro e
    apply (pi_norm_le_iff_of_nonneg hK).mpr
    intro q
    change |O (l e q) q*O (r e q) q-V (l e q) q*V (r e q) q|≤K
    exact (effective_proxy_bounded_abs_prod_diff hU hL (hO _ _) (hV _ _) (hD _ _) (hD _ _)).trans
      (by unfold K; nlinarith only [show 0≤(Fintype.card T:ℝ)*(3*U^2+B)*L by positivity])

#print axioms effective_proxy_rhs_cap
#print axioms effective_proxy_rhs_lip
end
end JSP960.TrueFourCycle
