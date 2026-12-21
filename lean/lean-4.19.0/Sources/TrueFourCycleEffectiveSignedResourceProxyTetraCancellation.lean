module

public import TrueFourCycleEffectiveSignedResourceProxyTetraLocalScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

/-- Exact cancellation of the no-rival mass. Both readout products
use the same bare winning-face time integral. -/
theorem effective_proxy_tetra_cancel_first_mass {n : ℕ} (f g m : Fin n→ℝ) {E : ℝ}
    (hf : ∀ j,|f j-m j|≤E) (hg : ∀ j,|g j-m j|≤E) :
    |-(∑ j,f j)+(∑ j,g j)|≤2*n*E := by
  rw [←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have H (j : Fin n) : |-f j+g j|≤2*E := by
    rw [show -f j+g j=(g j-m j)-(f j-m j) by ring]
    exact (abs_sub _ _).trans (by linarith only [hf j,hg j])
  refine (sum_le_sum fun j _=>H j).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  ring

theorem effective_proxy_tetra_competing_winner_bare_bounds
    {M I J K U a b : ℝ}
    (hIU : 0≤I ∧ I≤a) (hJU : 0≤J ∧ J≤b)
    (hK : 0≤K ∧ K≤I+J) (hU : U=M-(I+J)+K) :
    0≤M-U ∧ M-U≤a+b := by
  constructor
  · linarith only [hK.2,hU]
  · linarith only [hIU.2,hJU.2,hK.1,hU]

/-- Moment-to-conditional scalar formula. The simultaneous contrast
only subtracts the two disjoint groups' probability product. -/
theorem effective_proxy_tetra_half_brace_factor
    {a b c x xyz xy s t Δ : ℝ}
    (E₀ E₁ E₂ E₀₁₂ E₁₂ : ℝ)
    (ha : E₀=a*(1-x)) (hb : E₁=b*(1-s)) (hc : E₂=c*(1-t))
    (h123 : E₀₁₂=a*b*c*(1-xyz)) (h23 : E₁₂=b*c*(1-xy))
    (hΔ : Δ=xy) :
    E₀₁₂-E₀*E₁₂=a*b*c*(-xyz+x+xy-x*xy) ∧
    E₁₂-E₁*E₂=b*c*(-Δ+s+t-s*t) := by
  rw [ha,hb,hc,h123,h23,hΔ]
  constructor <;> ring

#print axioms effective_proxy_tetra_cancel_first_mass
#print axioms effective_proxy_tetra_half_brace_factor
end
end JSP960.TrueFourCycle
