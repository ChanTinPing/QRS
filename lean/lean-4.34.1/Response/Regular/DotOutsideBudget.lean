module

public import Response.Regular.DotOutsideExponents
public import Response.Regular.DotOutsideBothEndpoints
@[expose] public section

/-! Deterministic budget conversion from the joined finite oracle bound to
an exponential decay form. -/

open Finset Real Response.ER
noncomputable section
namespace Response.Regular.DotOuter

theorem reserve_mult_bound {δ g N : ℝ} {T r : ℕ}
    (hδ : 0 < δ) (hg : 0 < g) (hN : 0 < N)
    (hT : (T:ℝ) ≤ N) (hr : δ*N/4 ≤ (r:ℝ)-1) :
    (1 + 1/(2*g*((r:ℝ)-1)))^T ≤ exp (2/(g*δ)) := by
  have rr : 0 < (r:ℝ)-1 :=
    (div_pos (mul_pos hδ hN) (by norm_num)).trans_le hr
  have dr : 0 < 2*g*((r:ℝ)-1) := by positivity
  have hn : 0 ≤ (T:ℝ) := Nat.cast_nonneg _
  have mins : 2*g*(δ*N/4) ≤ 2*g*((r:ℝ)-1) :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  have b : (T:ℝ)/(2*g*((r:ℝ)-1)) ≤ 2/(g*δ) := by
    apply (div_le_div_iff₀ dr (mul_pos hg hδ)).mpr
    have se := mul_le_mul_of_nonneg_right hT (mul_pos hg hδ).le
    have qt := mul_le_mul_of_nonneg_left mins (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith only [se,qt]
  refine (hybrid_exp_factor (one_div_nonneg.mpr dr.le) T).trans ?_
  rw [mul_one_div]
  exact exp_le_exp.mpr b

theorem hard_occupancy_rate_bound {z a q γ δ : ℝ} (hz : 0 < z) (ha : 0 < a) (hq : 0 < q)
    (hg : 0 < γ) (hal : log a ≤ 0) (hql : log (dummyWeight q γ) ≤ 0)
    {n d T : ℕ} (hT : T ≤ n*d)
    (cut1 : (T:ℝ) ≤ (1-δ)*((n:ℝ)*(d:ℝ)))
    (cut2 : (1-δ)*((n:ℝ)*(d:ℝ))-1 ≤ (T:ℝ)) :
    (z^((n:ℝ)*γ)/(a^γ)^(n*d-T))/(dummyWeight q γ)^T ≤
      exp (γ*(n:ℝ)*reserveRate z a q d δ γ - γ*log a) := by
  have hp : 0 < dummyWeight q γ := by unfold dummyWeight; positivity
  have powa : (a^γ)^(n*d-T) = exp (γ*((n:ℝ)*(d:ℝ)-T)*log a) := by
    rw [rpow_def_of_pos ha, ← exp_natCast_mul]
    congr 1
    push_cast [Nat.cast_sub hT]
    ring
  have zpow : z^((n:ℝ)*γ) = exp (γ*(n:ℝ)*log z) := by
    rw [rpow_def_of_pos hz]
    congr 1
    ring
  have powM : dummyWeight q γ ^ T = exp ((T:ℝ)* log (dummyWeight q γ)) := by
    rw [exp_natCast_mul,exp_log hp]
  rw [zpow,powa,powM,← exp_sub,← exp_sub]
  exact exp_le_exp.mpr (rounding_does_not_shift_rate hg cut1 cut2 hal hql)

#print axioms reserve_mult_bound
#print axioms hard_occupancy_rate_bound
end Response.Regular.DotOuter

