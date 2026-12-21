module

public import ZigzagProfileOrder
@[expose] public section

/-! Every admissible residual size retains an expected count within
a factor n^0.16 of the full count. Extract only the exponent, avoiding
any uniform assumptions about convergence of the chosen sizes. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Residue FibreRepair
variable {n b x : ℕ → ℕ} {a : ℝ}

theorem expected_residue {n x c : ℕ} (hn : 0 < n) (hc : c ≤ x) (hcx : c ≤ n)
    {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) (cost : -(29/10:ℝ) * log ρ ≤ d)
    (room : ρ*n ≤ ((x-c:ℕ):ℝ)) (size : (c:ℝ) ≤ (29/10)*log n) :
    (n:ℝ)^(-d) * expected n c ≤ expected x c := by
  have np : 0 < (n:ℝ) := by positivity
  have e : ρ ≤ ((x-c:ℕ):ℝ)/n := (le_div_iff₀ np).mpr room
  have bound : ρ^c ≤ (x.choose c:ℝ)/n.choose c :=
    (pow_le_pow_left₀ hρ.le e c).trans (choose_lower hn hc hcx)
  have log_lo : -(d/(29/10)) ≤ log ρ := by linarith
  have hln : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have power : (n:ℝ)^(-d) ≤ ρ^c := by
    rw [rpow_def_of_pos np, ← exp_log hρ, ← exp_natCast_mul]
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left log_lo (Nat.cast_nonneg c),
      mul_le_mul_of_nonneg_right size (div_nonneg hd (by norm_num : (0:ℝ) ≤ 29/10)), hln]
  have choose_pos : (0:ℝ) < n.choose c := by exact_mod_cast Nat.choose_pos hcx
  unfold expected
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ choose_pos).mp (power.trans bound)) (by positivity)

theorem part_bound (h : Peak n b a)
    (hx : ∀ᶠ i in atTop, 9499*n i ≤ 10000*x i ∧ x i ≤ n i) :
    ∀ᶠ i in atTop, (n i:ℝ)^(-(0.16:ℝ))*expected (n i) (b i) ≤ expected (x i) (b i) ∧
      expected (x i) (b i) ≤ expected (n i) (b i) := by
  have hr : -(29/10:ℝ) * log 0.949 ≤ 0.16 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(0.949:ℝ)⁻¹)
    rw [log_inv] at hh
    linarith only [hh]
  have hg : 2/log 2 < 29/10 := (div_lt_iff₀ base_pos).mpr (by linarith [log_two_gt_d9])
  have hs := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<10000)).mul h.small).smaller
    (OrderAt.base h.large) h.large (by norm_num)
  filter_upwards [hx,h.large.eventually (eventually_gt_atTop 0),hs,h.size.eventually (gt_mem_nhds hg),
    (large_log.comp h.large).eventually (eventually_gt_atTop 0)]
    with i hx' hn hi hb hl
  have hc : 10000*b i ≤ n i := by exact_mod_cast hi.le
  have he : b i ≤ x i := by omega
  refine ⟨expected_residue hn he (by omega) (by norm_num) (by norm_num) hr ?_
    ((div_lt_iff₀ (show 0 < log (n i) from hl)).mp hb).le,?_⟩
  · rw [Nat.cast_sub he]
    have ht : (9499:ℝ)*n i ≤ 10000*x i := by exact_mod_cast hx'.1
    linarith only [hi,ht,Nat.cast_nonneg (α:=ℝ) (n i)]
  unfold expected
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_mono _ hx'.2)) (by positivity)

theorem part_order (h : Peak n b a)
    (hx : ∀ᶠ i in atTop, 9499*n i ≤ 10000*x i ∧ x i ≤ n i) :
    OrderAt n (fun i => (x i:ℝ)) 1 ∧ Tendsto x atTop atTop := by
  have ht := (OrderAt.base h.large).div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2))
  rw [sub_zero] at ht
  constructor
  · refine Root.sandwich_order ht (OrderAt.base h.large) h.large ?_
    filter_upwards [hx] with i hi
    exact ⟨(div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
      exact_mod_cast (show n i ≤ x i*2 by omega)),Nat.cast_le.mpr hi.2⟩
  refine tendsto_atTop.2 fun z => ?_
  filter_upwards [hx,h.large.eventually (eventually_ge_atTop (2*z))] with i hi he
  omega

#print axioms part_bound
end Response.Zigzag.Replica.Profile
