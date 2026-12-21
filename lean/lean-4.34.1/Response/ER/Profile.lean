module

public import Response.ER.Bridge
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
open Real Finset Filter
open scoped Topology
noncomputable section
namespace Response.ER.Delay

def profile (B : ℝ) (u : ℕ) := cost B u * exp (2*B) + 2*small B u * u

theorem grows : Tendsto root atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/480)).comp tendsto_natCast_atTop_atTop

theorem eventually_good (B : ℝ) : ∀ᶠ u in atTop, good B u := by
  have h1 := grows.eventually (eventually_ge_atTop 18)
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp grows).const_mul (exp (2*B))
  rw [mul_zero] at h2
  have hl := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/480)).bound
    (by norm_num : (0:ℝ) < 1/2))
  have h3 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hl
  have h4 := grows.eventually (eventually_ge_atTop (2*log 4))
  filter_upwards [h1,h2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    h3,h4,eventually_gt_atTop 0] with u hx he hh h4 hu
  refine ⟨hx,?_,le_of_lt he⟩
  simp only [Real.norm_eq_abs] at hh
  change |log u| ≤ _ * |root u| at hh
  rw [abs_of_nonneg (by linarith : 0 ≤ root u)] at hh
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith [le_abs_self (log u)]

theorem power_root (u : ℕ) : (u:ℝ) ^ ((83:ℝ)/80) = root u ^ 498 := by
  rw [root,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem exp_vanish (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun u => root u ^ k * exp (-b * root u)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,Real.rpow_natCast] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k b hb).comp grows

theorem profile_limit (B : ℝ) :
    Tendsto (fun u : ℕ => (u:ℝ) ^ ((83:ℝ)/80) * profile B u) atTop
      (𝓝 (4*exp (2*B)^2)) := by
  have h := ((tendsto_const_nhds (x := 4*exp (2*B)^2)).add
    ((exp_vanish 498 (log_pos (by norm_num : (1:ℝ)<2))).mul_const (exp (2*B)))).add
    ((exp_vanish 978 zero_lt_one).mul_const (2*exp (2*B)))
  simp only [zero_mul,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_good B] with u hu
  have hx : 0 < root u := by linarith [hu.1]
  simp only [profile,cost,small,hu,ite_true,power_root,neg_mul,one_mul,mul_comm (root u) (log 2)]
  rw [root_power u]
  have hi : root u ^ 498 * (root u ^ 498)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  linear_combination -4 * exp (2*B)^2 * hi

theorem profile_bound (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℕ, 0 < u → profile B u ≤ C * (u:ℝ) ^ (-(83:ℝ)/80) := by
  obtain ⟨D,hD⟩ := (profile_limit B).bddAbove_range
  refine ⟨max D 1,by positivity,?_⟩
  intro u hu
  rw [neg_div,Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact (hD (Set.mem_range_self u)).trans (le_max_left _ _)
end Response.ER.Delay
