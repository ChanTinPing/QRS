module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedIntegralCut
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedRawLedger
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Undo the phase normalization only after signed matrix grouping.
The phase-level total pays D e^u while the physical endpoint pair
multiplies by Q², leaving exactly DQ for the common raw covariance. -/
theorem effective_proxy_signed_phase_raw_restore
    (M F G : Matrix I I ℝ) (hM : ∀ x y,0≤M x y)
    {D u A : ℝ} (_hD : 0≤D)
    (m : I→ℝ) (hm : ∀ x,m x∈Icc 0 (2*Real.exp (-u)))
    (hExact : ∀ x y,G x y=(m x*m y)*F x y)
    (hF : effectiveOccupiedAbs M F≤A*D*Real.exp u) :
    effectiveOccupiedAbs M G≤(4*A)*D*Real.exp (-u) := by
  let Q := Real.exp (-u)
  have hQ : 0≤Q := Real.exp_nonneg _
  have hE : Real.exp u*Q=1 := by
    unfold Q
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hLocal (x y : I) : |G x y|≤(4*Q^2)*|F x y| := by
    rw [hExact,abs_mul,abs_mul,abs_of_nonneg (hm x).1,abs_of_nonneg (hm y).1]
    have H := mul_le_mul (hm x).2 (hm y).2 (hm y).1 (show 0≤2*Q by positivity)
    exact (mul_le_mul_of_nonneg_right H (abs_nonneg _)).trans_eq (by ring)
  have hAll : effectiveOccupiedAbs M G≤(4*Q^2)*effectiveOccupiedAbs M F := by
    unfold effectiveOccupiedAbs
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_sum]
    exact sum_le_sum fun y _=>
      (mul_le_mul_of_nonneg_left (hLocal x y) (hM x y)).trans_eq (by ring)
  refine hAll.trans ((mul_le_mul_of_nonneg_left hF (by positivity)).trans_eq ?_)
  calc
    _ = (4*A)*D*Q*(Real.exp u*Q) := by ring
    _ = _ := by rw [hE,mul_one]

#print axioms effective_proxy_signed_phase_raw_restore
end
end JSP960.TrueFourCycle
