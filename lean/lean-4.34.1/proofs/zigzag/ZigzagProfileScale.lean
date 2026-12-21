module

public import ZigzagProfileScore
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
variable {u B : ℕ → ℕ} {a : ℝ} {n b x : ℕ}

theorem scales (h : Peak u B a) :
    ∀ᶠ i in atTop, ∀ x : ℕ, u i ≤ 2*x → x ≤ u i → ScaleFits (B i) x := by
  have hz := (slack_small h).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop h.big)
  have hl := (log_ratio.comp h.big).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop h.big)
  have hr := h.size.inv₀ (div_pos (by norm_num) base_pos).ne'
  rw [inv_div] at hr
  rw [zero_add] at hz hl
  filter_upwards [h.big.eventually (eventually_ge_atTop 20000),h.large.eventually
      (eventually_gt_atTop 0),hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<0.0002)),
    hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<0.0002)),
    hr.eventually (lt_mem_nhds (show log 2/2 - 0.0001 < log 2/2 by linarith)),
    hr.eventually (gt_mem_nhds (show log 2/2 < log 2/2 + 0.0001 by linarith))]
      with i hb hn hs hh ht ht' x hx hx'
  have hp : 0 < (B i:ℝ) := by linarith
  simp only [Function.comp_apply,← add_div,div_lt_iff₀ hp] at hs hh
  simp only [inv_div] at ht ht'
  change log 2/2 - 0.0001 < log (u i) / B i at ht
  change log (u i) / B i < log 2/2 + 0.0001 at ht'
  rw [lt_div_iff₀ hp] at ht
  rw [div_lt_iff₀ hp] at ht'
  have xp : 0 < x := by omega
  have hn' : (0:ℝ) < u i := by positivity
  have he := log_le_log hn' (show (u i:ℝ) ≤ 2*x by exact_mod_cast hx)
  rw [log_mul (by norm_num) (by positivity)] at he
  refine ⟨by exact_mod_cast (show (6001:ℝ) ≤ B i by linarith),hs.le,hh.le,?_,?_⟩
  · linarith only [ht,hb,he,log_two_lt_d9]
  linarith only [ht',hp,log_le_log (by positivity : (0:ℝ) < x) (Nat.cast_le.mpr hx')]

#print axioms scales
end Response.Zigzag.Replica.Profile
