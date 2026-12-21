module

public import ERMixFee
@[expose] public section

/-! The square saved at an interior colour dominates the
fluctuation uniformly for sufficiently large k. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)

def highCost (hk : 2 ≤ k) (d : ℝ) (a : Fin k) :=
  (k:ℝ) * E G d (fun s => entropyMass (Ta hk G a s)) + 4 * (r G - t G a a)^2
def innerCost (hk : 2 ≤ k) (d : ℝ) (a : Fin k) :=
  (k:ℝ) * E G d (fun s => Ta hk G a s * log (T hk G s)) + 1

theorem square_win {x : ℝ} (h : 0.0000005 ≤ x) (u : x ≤ 1-0.000001) :
    max (2*x-1) 0 + 0.00000000000025 ≤ x^2 := by
  rcases le_total (2*x-1) 0 with e|e
  · rw [max_eq_right e]; nlinarith
  · rw [max_eq_left e]; nlinarith

variable (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) (hs : 0 < phi k d (Chart.priorLaw G.law))

include w hw hs in
theorem high_prices (a : Fin k) :
    highCost G w.hk d a ≤ fee G d a + 100*(log k/(k:ℝ)^2) ∧
    highCost G w.hk d a ≤ direct G d a + 3*(log k/k) := by
  have h := high_self G w hw a
  rw [phi_eq w.hk] at hs
  have c : C w.hk G d ≤ baseline G d := (sub_pos.mp hs).le
  have v : highCost G w.hk d a ≤ fee G d a + 100*(log k/(k:ℝ)^2) := by
    unfold highCost fee
    linarith only [h,c,high_margin G w a]
  have kp := w.kp
  have b : 100*(log k/(k:ℝ)^2) ≤ log k/k := by
    field_simp
    nlinarith [w.huge,w.Lpos]
  exact ⟨v,by linarith only [b,v,(fee_interval G w a).2]⟩

include w hw in
theorem inner_prices (huge : (10:ℝ)^80 ≤ log k) (a : Fin k)
    (lo : 0.000001 < t G a a) (hi : t G a a < 1-0.000001) :
    innerCost G w.hk d a + 0.000000000000001*log k ≤ fee G d a ∧
    innerCost G w.hk d a ≤ direct G d a := by
  have e := square_win (show 0.0000005 ≤ g G a by linarith [(g_range G a).1])
    ((g_range G a).2.trans hi.le)
  have m := mul_le_mul_of_nonneg_right e w.Lpos.le
  have sq : g G a ^ 2 ≤ 1 := by nlinarith [g_nn G a,(g_range G a).2]
  have c := mul_le_mul_of_nonneg_right (rate_window w).1 (sq_nonneg (g G a))
  have u := mul_le_mul_of_nonneg_left sq (div_nonneg w.Lpos.le w.kp.le)
  have b : 10^20 ≤ √(log k) := (le_sqrt (by norm_num) w.Lpos.le).mpr (by linarith)
  have y := mul_le_mul_of_nonneg_right b (sqrt_nonneg (log k))
  rw [Real.mul_self_sqrt w.Lpos.le] at y
  have f := (fee_interval G w a).1
  unfold direct at f
  unfold direct innerCost
  constructor <;> linarith only [m,u,y,c,f,huge,tiny_rate w,interior G w hw a]

#print axioms high_prices
#print axioms inner_prices
end Response.ERLower.Mixed
