module

public import Response.Regular.DiscountRate
public import Response.Regular.HardEndpointLog
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem penalty_power {k m A : ℝ} (hk : 0 < k) (hl : 0 ≤ log k)
    (ha : 0 ≤ A) (h : A ≤ exp (log k*(1/100)))
    (hd : 1999/1000*k*log k ≤ m) :
    k*(A^2 * exp (-m*((9/10)/k))) ≤ 1 := by
  have a := mul_le_mul_of_nonneg_right hd (show 0 ≤ (9/10)/k by positivity)
  rw [show 1999/1000*k*log k * ((9/10)/k) = (17991/10000)*log k by field_simp; ring] at a
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ha h 2) (exp_pos _).le) hk.le).trans ?_
  conv_lhs => lhs; rw [← exp_log hk]
  rw [← exp_natCast_mul,← exp_add,← exp_add,exp_le_one_iff]
  push_cast
  linarith only [hl,a]

theorem penalty_small {k m M e t : ℝ} (hk : 0 < k) (hl : 1 ≤ log k)
    (hm : 1 ≤ M) (ht : 0 < t) (hb : t ≤ 1/2) (hd : 1999/1000*k*log k ≤ m)
    (large : (1/10^20)/k ≤ e)
    (cap : 1+2*M*exp 1 ≤ exp (log k*(t/10^8)))
    (big : (log 1024+2)*10^23/t ≤ log k) :
    endpointPenalty k m M e + 1 ≤ m*t/48*e := by
  have l : 0 ≤ log k := by linarith
  have mp : 0 < M := by linarith
  have h : 0 ≤ 1+2*M*exp 1 := by positivity
  have w := penalty_power hk l h (cap.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith) l))) hd
  have c := log_le_log (show 0 < 1+2*M*exp 1 by positivity) cap
  rw [log_exp] at c
  rw [div_le_iff₀ hk] at large
  rw [div_le_iff₀ ht] at big
  have v : 0 ≤ e := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ e*k) hk
  have r := mul_le_mul_of_nonneg_right hd (mul_nonneg ht.le v)
  have u := mul_le_mul_of_nonneg_left c (show 0 ≤ 128000*k*e by positivity)
  have p := mul_le_mul_of_nonneg_left large (mul_nonneg l ht.le)
  unfold endpointPenalty
  linarith only [w,big,r,u,p,mul_nonneg l ht.le]

theorem uniform_penalty (C : ℝ) {t : ℝ} (ht : 0 < t) (hb : t ≤ 1/2) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, |(d:ℝ)-2*k*log k| ≤ C*log k →
      ∀ e : ℝ, (1/10^20)/(k:ℝ) ≤ e →
        endpointPenalty k ((d+1:ℕ):ℝ) (slotDiscount k d t) e + 1 ≤ ((d+1:ℕ):ℝ)*t/48*e := by
  filter_upwards [uniform_slot_window C,eventually_ge_atTop (1:ℕ),
    uniform_discount C ht (show 0 < t/10^8 by positivity),
    (log_grows (show Tendsto (fun i : ℕ => i) atTop atTop from tendsto_id)).eventually
      (eventually_ge_atTop ((log 1024+2)*10^23/t))] with k s hk u big
  intro d win e he
  have h : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  exact penalty_small (by linarith) (s d win).1 (discount_pos h ht) ht hb
    (s d win).2.1 he (u d win) big

end Response.Regular
