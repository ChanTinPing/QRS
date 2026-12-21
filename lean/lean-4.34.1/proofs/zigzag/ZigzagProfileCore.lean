module

public import ZigzagProfileBill
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt FibreRepair.Witness
variable {u B : ℕ → ℕ} {a : ℝ} {n b i x : ℕ}

def core (n b : ℕ) := log b + ((b:ℝ)-1)*log 2/2 - log n

theorem class_log (b : ℕ) :
    log (d b) = Lfac b + b*((b:ℝ)-1)/2*log 2 := by
  rw [d,log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (by positivity),
    log_pow,Nat.cast_choose_two]
  rfl

theorem core_interval (hb : 1 ≤ b) (hn : 1 ≤ n) :
    log (d b/(n:ℝ)^b)/b + 1 - (log b + 1)/b ≤ core n b ∧
    core n b ≤ log (d b/(n:ℝ)^b)/b + 1 := by
  rw [log_div (d_pos _).ne' (by positivity),class_log,log_pow]
  have hl := Lfac_lower b
  have hu := Lfac_upper b
  unfold mainTerm at hl hu
  unfold core
  constructor <;> field_simp <;> linarith only [hl,hu]

theorem core_limit (h : Peak u B a) :
    Tendsto (fun i => core (u i) (B i)) atTop (𝓝 (1-a*log 2/2)) := by
  have h1 := (Root.divisor_order h).rate.div h.size (div_pos (by norm_num) base_pos).ne'
  have h2 := (log_ratio.comp h.big).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop h.big)
  rw [zero_add] at h2
  have h3 := h1.add_const 1
  rw [show -a / (2 / log 2)+1 = 1 - a*log 2/2 by rw [div_div_eq_mul_div];ring] at h3
  have h4 := h3.sub h2
  rw [sub_zero] at h4
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 h3
  all_goals
    filter_upwards [h.large.eventually (eventually_ge_atTop 1),h.small.pos,
      (large_log.comp h.large).eventually (eventually_gt_atTop 0)] with j hn hb hl
    change 0 < log (u j) at hl
    have ht := core_interval (b:=B j) (by exact_mod_cast hb : 0 < B j) hn
    simp only [Pi.div_apply,div_div_div_cancel_right₀ hl.ne']
    first | exact ht.2 | simpa only [Function.comp_apply,← add_div] using ht.1

#print axioms core_limit
end Response.Zigzag.Replica.Profile
