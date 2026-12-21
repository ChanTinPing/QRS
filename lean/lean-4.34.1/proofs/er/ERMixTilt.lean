module

public import ERMixLog
@[expose] public section

/-! The tilted Poisson log likelihood has a controlled mean and
variance. At a zero likelihood the marks need not equal its logarithm. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)

def logRel (a : Fin k) (z : G.D × G.X) := log (rel G a z)
def center (d : ℝ) (a : Fin k) := d * avg G.joint (fun z => entropyMass (rel G a z))

theorem L_mark (a : Fin k) (s : Sample G) (h : L G a s ≠ 0) :
    log (L G a s) = marks G (logRel G a) s := by
  rw [L_prod,product] at h ⊢
  exact Real.log_prod (prod_ne_zero_iff.mp h)

include w
theorem center_le (a : Fin k) : center G d a ≤ 2*log k*g G a + 1 := by
  have h := Probe.mono G.joint (rel_mass G w a)
  rw [Probe.add,avg_sub,Probe.scale,avg_P] at h
  have q : (k:ℝ) * avg G.joint (fun z => entropyMass (rel G a z)) ≤
      g G a + 6/k := by
    have e := mul_le_mul_of_nonneg_left h w.kp.le
    have f := mul_le_mul_of_nonneg_left (r_unit G w.hk).2 (show 0 ≤ 6/(k:ℝ) by positivity)
    unfold r at f
    unfold g
    linarith only [e,f]
  have p := (mul_le_mul_of_nonneg_left q (div_nonneg w.pos.le w.kp.le)).trans
    (mul_le_mul_of_nonneg_right (Low.rate w) (by
    exact add_nonneg ((div_nonneg (t_nn G a a) (by norm_num)).trans (g_range G a).1)
      (by positivity)))
  rw [←mul_assoc,div_mul_cancel₀ _ w.kp.ne'] at p
  unfold center
  have f := tiny_rate w
  simp only [div_eq_mul_inv] at p f
  linarith [div_nonneg w.Lpos.le w.kp.le]

theorem tilt_square (a : Fin k) :
    E G d (fun s => L G a s * (marks G (logRel G a) s - center G d a)^2) ≤ 128 * log k := by
  rw [L_prod]
  unfold center entropyMass
  refine (E_mark_centered G _ (logRel G a) w.pos.le (rel_avg G w a)).le.trans ?_
  have h := Probe.mono G.joint (rel_sq G w a)
  rw [Probe.scale,Probe.add,avg_P] at h
  have e : (k:ℝ) * avg G.joint (fun z => rel G a z * logRel G a z ^ 2) ≤ 64 := by
    have q := (r_unit G w.hk).2
    unfold r at q
    unfold logRel
    linarith only [mul_le_mul_of_nonneg_left h w.kp.le,q]
  have f := (mul_le_mul_of_nonneg_left e (div_nonneg w.pos.le w.kp.le)).trans
    (mul_le_mul_of_nonneg_right (Low.rate w) (by norm_num))
  rw [←mul_assoc,div_mul_cancel₀ _ w.kp.ne'] at f
  linarith only [f]

#print axioms center_le
#print axioms tilt_square
end Response.ERLower.Mixed
