module

public import Response.ER.Second
public import Response.ER.Marked
@[expose] public section
open Real
noncomputable section
namespace Response.ER.Channel
variable {k : ℕ}

def invbase (k : ℕ) := (1-1/(k:ℝ))⁻¹

theorem prior_bound (hk : 2 ≤ k) (us : List ℝ) (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) :
    (ER.Z k us)⁻¹ ≤ 1+(invbase k)^us.length/k := by
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hq := base_pos hk
  have hh : (1-1/(k:ℝ))^us.length ≤ avoiding k 1 us := by
    induction us with
    | nil => simp [avoiding]
    | cons u us ih =>
      have ht := hu u (by simp)
      have he : avoiding k 1 (u::us) = (1-(1-u)/(k:ℝ))*avoiding k 1 us := by simp [avoiding]
      rw [he,List.length_cons,pow_succ']
      exact mul_le_mul (sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hp.le) _)
        (ih (fun v hv => hu _ (List.mem_cons_of_mem _ hv))) (by positivity)
        (hq.le.trans (sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hp.le) _))
  have ha := (avoiding_bounds hk us hu).1
  have hv : 0 < vOne k us := mul_pos hp ha
  apply (inv_anti₀ (div_pos hv (by positivity)) (z_fraction hk us hu)).trans
  rw [inv_div,add_div,div_self hv.ne',add_comm]
  apply add_le_add le_rfl
  rw [invbase,inv_pow,vOne,one_div,mul_inv,div_eq_mul_inv,mul_comm]
  gcongr
end Response.ER.Channel
