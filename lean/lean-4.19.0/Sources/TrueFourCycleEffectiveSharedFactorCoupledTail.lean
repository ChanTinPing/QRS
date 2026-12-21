module

public import TrueFourCycleEffectiveSharedFactorFactorialTail
public import TrueFourCycleEffectiveSharedFactorLengthChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

theorem effective_shared_length_index_eq_filter {K : ℕ} (hK : 2≤K) :
    effectiveSharedLengthIndex K =
      ((range K) ×ˢ (range K)).filter (fun p=>p.1+p.2≤K-2) := by
  ext p
  simp only [effectiveSharedLengthIndex,mem_filter]
  exact and_congr_right (fun _=>by omega)

theorem effective_shared_factor_coupled_tail_scaled (K : ℕ) (hK : 2≤K)
    (f : ℕ×ℕ→ℝ) {a b C : ℝ} (ha : 0≤a) (hb : 0≤b) (hC : 0≤C)
    (hF : ∀ p∈(range K) ×ˢ (range K), |f p|≤C*effectiveFactorialLengthWeight a b p) :
    |(∑ p∈(range K) ×ˢ (range K),f p)-(∑ p∈effectiveSharedLengthIndex K,f p)| ≤
      C*Real.exp (2*(a+b))/(2:ℝ)^(K-1) := by
  rw [effective_shared_length_index_eq_filter hK]
  have hx : K-2+1=K-1 := by omega
  rw [←hx]
  refine (effective_coupled_length_genfun ((range K) ×ˢ (range K)) Prod.fst Prod.snd
    (K-2) f _ hF (show (1:ℝ)≤2 by norm_num)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp_rw [show ∀ p : ℕ×ℕ, (2:ℝ)^(p.1+p.2)*(C*effectiveFactorialLengthWeight a b p) =
    C*((2:ℝ)^(p.1+p.2)*effectiveFactorialLengthWeight a b p) from fun _=>by ring, ←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (effective_rectangular_genfun_factorial (range K) (range K) (B:=2) ha hb (by norm_num)) hC

#print axioms effective_shared_factor_coupled_tail_scaled
end
end JSP960.TrueFourCycle
