module

public import TrueFourCycleEffectiveSignedResourceProxyPathLogSquareTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped BigOperators
noncomputable section

/-- A path with p+q ordinary steps and a fixed number o of central
steps is cut by total support length. This works for either spoke
picture or one shared mark, without deleting a big common rectangle
that also contains admissible paths. -/
theorem effective_proxy_shifted_positive_phase_tail
    (s t : Finset ℕ) {M o : ℕ} (hM : o≤M)
    (f : ℕ×ℕ→ℝ) {U V C : ℝ} (hU : 0≤U) (hV : 0≤V) (hC : 0≤C)
    (hF : ∀ p∈s ×ˢ t,|f p|≤C^(p.1+p.2)*effectiveFactorialLengthWeight U V p) :
    |(∑ p∈s ×ˢ t,f p) -
      (∑ p∈(s ×ˢ t).filter (fun p=>p.1+p.2+o≤M),f p)|≤
        Real.exp (2*C*(U+V))/(2:ℝ)^(M-o+1) := by
  classical
  have hEq : ((s ×ˢ t).filter fun p=>p.1+p.2+o≤M)=
      ((s ×ˢ t).filter fun p=>p.1+p.2≤M-o) := by
    ext p
    simp only [mem_filter]
    constructor <;> rintro ⟨hp,H⟩ <;> exact ⟨hp,by omega⟩
  have hBound (p : ℕ×ℕ) (hp : p∈s ×ˢ t) :
      |f p|≤effectiveFactorialLengthWeight (C*U) (C*V) p := by
    refine (hF p hp).trans_eq ?_
    unfold effectiveFactorialLengthWeight
    rw [pow_add,mul_pow,mul_pow]
    ring
  rw [hEq]
  exact (effective_coupled_factorial_length_price s t (M-o) f
    (mul_nonneg hC hU) (mul_nonneg hC hV) hBound).trans_eq (by ring)

#print axioms effective_proxy_shifted_positive_phase_tail
end
end JSP960.TrueFourCycle
