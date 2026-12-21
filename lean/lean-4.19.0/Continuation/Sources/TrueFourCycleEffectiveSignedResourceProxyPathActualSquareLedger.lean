module

public import TrueFourCycleEffectiveSignedResourceProxyNativeStopLocal
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Real MeasureTheory
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

/-- Repeated-diagonal payment through the *same* safe proxy. The first
leg can use a generous bounded cap because its L1 cost is sublinear;
the second must retain its small common-field pointwise cap. -/
theorem effective_proxy_same_witness_square_ledger {I : Type*} [Fintype I]
    (p x m : I→ℝ) {A B L M : ℝ}
    (hA : ∀ i,|p i-x i|≤A) (hB : ∀ i,|x i-m i|≤B)
    (hL : (∑ i,|p i-x i|)≤L) (hM : (∑ i,|x i-m i|)≤M)
    (hA₀ : 0≤A) (hB₀ : 0≤B) :
    (∑ i,(p i-m i)^2)≤2*A*L+2*B*M := by
  have hPoint (d b a : ℝ) (h : |d-b|≤a) : (d-b)^2≤a*|d-b| := by
    calc
      _ = |d-b| * |d-b| := by rw [←sq,sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (abs_nonneg _)
  calc
    _ ≤ ∑ i,(2*A*|p i-x i|+2*B*|x i-m i|) := by
      refine sum_le_sum fun i _=>?_
      have h₁ := hPoint (p i) (x i) A (hA i)
      have h₂ := hPoint (x i) (m i) B (hB i)
      nlinarith only [h₁,h₂,sq_nonneg ((p i-x i)-(x i-m i))]
    _ = 2*A*(∑ i,|p i-x i|)+2*B*(∑ i,|x i-m i|) := by simp_rw [sum_add_distrib,mul_sum]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left hL (by positivity))
      (mul_le_mul_of_nonneg_left hM (by positivity))

/-- The safe box gives absolute deviation at the true private terminal
scale, with the extra rho still present (no division by an error). -/
theorem effective_proxy_safe_terminal_absolute
    {E T : Type*} [Fintype E] [Fintype T] [DecidableEq T]
    (Γ : Catalog (E:=E) (T:=T)) (hit : E→T→ℝ→ℝ)
    (x : EffectiveProxyState E T) (t : ℝ) {Q ρ : ℝ}
    (hρ : 0≤ρ)
    (hBox : max ‖effectiveProxyNativeZ Γ hit x t‖ ‖effectiveProxyNativeG Γ hit x t‖≤ρ/2)
    (hM : ∀ e,0 < Γ.survive hit e t ∧ Γ.survive hit e t≤2*Q) :
    ∀ e,|x.1 e-Γ.survive hit e t|≤Q*ρ := by
  intro e
  let m := Γ.survive hit e t
  have hm : 0 < m := (hM e).1
  have hN : |x.1 e/m-1|≤‖effectiveProxyNativeZ Γ hit x t‖ := by
    simpa only [effectiveProxyNativeZ,m,Real.norm_eq_abs] using
      norm_le_pi_norm (effectiveProxyNativeZ Γ hit x t) e
  have hU := hN.trans ((le_max_left _ _).trans hBox)
  have hEq : (x.1 e/m-1)*m=x.1 e-m := by field_simp [hm.ne']
  change |x.1 e-m|≤Q*ρ
  rw [←hEq,abs_mul,abs_of_pos hm]
  exact (mul_le_mul hU (hM e).2 hm.le (by positivity)).trans_eq (by ring)

#print axioms effective_proxy_same_witness_square_ledger
#print axioms effective_proxy_safe_terminal_absolute
end
end JSP960.TrueFourCycle
