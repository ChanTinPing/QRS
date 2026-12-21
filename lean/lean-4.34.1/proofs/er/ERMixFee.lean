module

public import ERMixBase
@[expose] public section

/-! In the small low block regime charge the complementary edge
at every colour. Elsewhere charge just the direct square. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)

def direct (d : ℝ) (a : Fin k) := rate k d * g G a ^ 2
def fee (d : ℝ) (a : Fin k) :=
  baseline G d - rate k d * ((r G ^ 2 - g G a ^ 2) * (1/(1-1/(k:ℝ))))

theorem g_nn (a : Fin k) : 0 ≤ g G a :=
  (div_nonneg (t_nn G a a) (by norm_num)).trans (g_range G a).1

theorem g_le_r (a : Fin k) : g G a ≤ r G := (g_range G a).2.trans (t_le_r G a)

include w
theorem inv_bounds : 1 ≤ 1/(1-1/(k:ℝ)) ∧ 1/(1-1/(k:ℝ)) ≤ 1+2/k := by
  have p := sub_pos.mpr (inv_lt w.hk)
  rw [le_div_iff₀ p,div_le_iff₀ p,one_mul]
  refine ⟨sub_le_self _ (by positivity),?_⟩
  have b : 1/(k:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith [w.huge])
  simp only [div_eq_mul_inv] at b ⊢
  nlinarith [inv_nonneg.mpr w.kp.le]

theorem fee_interval (a : Fin k) :
    direct G d a - 2*(log k/k) ≤ fee G d a ∧ fee G d a ≤ direct G d a + 2*(log k/k) := by
  let x := r G ^ 2 - g G a ^ 2
  have nn : 0 ≤ x := sub_nonneg.mpr (pow_le_pow_left₀ (g_nn G a) (g_le_r G a) _)
  have p : rate k d * x ≤ log k := by
    obtain ⟨l,h⟩ := r_unit G w.hk
    exact (mul_le_of_le_one_right (rate_pos w).le
      (show x ≤ 1 by unfold x; nlinarith [sq_nonneg (g G a)])).trans (rate_window w).2
  have e := mul_le_mul_of_nonneg_right p (show 0 ≤ 2/(k:ℝ) by positivity)
  have f := mul_le_mul_of_nonneg_left (inv_bounds w).2 (mul_nonneg (rate_pos w).le nn)
  have u := le_mul_of_one_le_right (mul_nonneg (rate_pos w).le nn) (inv_bounds w).1
  obtain ⟨y,z⟩ := baseline_interval G w
  unfold x at e f u
  unfold direct fee
  simp only [div_eq_mul_inv] at e f u y z ⊢
  constructor <;> linarith only [e,f,u,y,z]

theorem fee_floor (a : Fin k) : -(2*(log k/k)) ≤ fee G d a :=
  le_trans (by unfold direct; linarith [mul_nonneg (rate_pos w).le (sq_nonneg (g G a))])
    (fee_interval G w a).1

theorem high_margin (a : Fin k) :
    rate k d * ((r G ^ 2 - g G a ^ 2) * (1/(1-1/(k:ℝ)))) +
      4 * (r G - t G a a)^2 ≤
    d / k * deficit G a * (1-4/k) + 100*(log k/(k:ℝ)^2) := by
  have D := deficit_nn G a
  have m : (r G - t G a a)^2 ≤ deficit G a ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (t_le_r G a)) (sub_le_sub le_rfl (g_range G a).2) 2
  have z : r G ^ 2 - g G a ^ 2 ≤ 2*deficit G a - deficit G a ^ 2 := by
    have e := mul_le_mul_of_nonneg_right (r_unit G w.hk).2 D
    unfold deficit at e ⊢
    linarith
  have q := mul_le_mul_of_nonneg_left (inv_bounds w).2
    (sub_nonneg.mpr (pow_le_pow_left₀ (g_nn G a) (g_le_r G a) 2))
  have v := mul_le_mul_of_nonneg_right
    (z.trans (sub_le_self _ (sq_nonneg _))) (show 0 ≤ 2/(k:ℝ) by positivity)
  have p : (r G ^ 2 - g G a ^ 2) * (1/(1-1/(k:ℝ))) + deficit G a ^ 2/2 ≤
      2 * deficit G a * (1-4/k) + 100/((k:ℝ)^2) := by
    have s := sq_nonneg (deficit G a - 12/(k:ℝ))
    simp only [div_eq_mul_inv,←inv_pow] at q v s ⊢
    linarith only [s,q,v,z,sq_nonneg ((k:ℝ)⁻¹)]
  have rr : 4 ≤ rate k d / 2 := by linarith [rate_min w,w.hL]
  have j := mul_le_mul_of_nonneg_left p (rate_pos w).le
  have b := mul_le_mul_of_nonneg_right (rate_window w).2 (show 0 ≤ 100/((k:ℝ)^2) by positivity)
  have u := mul_le_mul_of_nonneg_right rr (sq_nonneg (deficit G a))
  rw [show d / (k:ℝ) = 2 * rate k d by unfold rate; ring]
  simp only [div_eq_mul_inv] at j b u ⊢
  linarith only [j,b,u,m]

#print axioms high_margin
end Response.ERLower.Mixed
