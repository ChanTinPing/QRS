module

public import ERMixCrossProd
public import ERMixCrossOne
@[expose] public section

/-! Poisson product bounds for a single square-root tilt, for two
such tilts, and for one tilt with one ordinary missing colour. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
namespace Cross
variable (h : Scale k d)

theorem root_prod (a : Fin k) (s : Sample G) :
    √(A G a s) = product G (root G a) s :=
  Real.sqrt_prod univ (fun i _ => sub_nonneg.mpr (P_unit G a (s.2 i)).2)

theorem K_pos (a : Fin k) : 0 < K G a := exp_pos _

variable (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1))
include h hw

theorem product_rate (m : ℕ) (hm : m ≤ 2)
    (f : G.D × G.X → ℝ) (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1) {e : ℝ} (he : 0 ≤ e)
    (le : (k:ℝ)*avg G.joint f ≤ k - m*r G + e) :
    E G d (fun s => product G f s / Z₀ h.hk G s) ≤
      6 * (k:ℝ) * exp (2*log k*e) / (k:ℝ)^(2*m) := by
  have kp := h.kp
  have q := mul_le_mul_of_nonneg_left le (div_nonneg h.pos.le kp.le)
  rw [← mul_assoc,div_mul_cancel₀ _ kp.ne',mul_add,mul_sub,div_mul_cancel₀ _ kp.ne'] at q
  have exp_b : exp (d*(avg G.joint f - 1)) * (k:ℝ)^(2*m) ≤ 2 * exp (2*log k*e) := by
    conv_lhs => rhs; rw [← h.exp_log,← Real.exp_natCast_mul]
    rw [← Real.exp_add,← div_le_iff₀ (exp_pos _),← Real.exp_sub]
    apply exp_small h
    push_cast
    have ml : (m:ℝ) ≤ 2 := by exact_mod_cast hm
    linarith only [q,mul_le_mul_of_nonneg_left (r_rate G h hw) (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_right (Low.rate h) he,
      mul_le_mul_of_nonneg_right ml (div_nonneg h.Lpos.le kp.le),div_nonneg h.Lpos.le kp.le]
  refine (weighted_prod G h f hf).trans ((le_div_iff₀ (pow_pos kp _)).mpr ?_)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left exp_b (by positivity : 0 ≤ 3*(k:ℝ))).trans_eq (by ring)

theorem root_rate (a : Fin k) :
    E G d (fun s => √(A G a s) / Z₀ h.hk G s) ≤ 6 * K G a / k := by
  simp_rw [root_prod]
  have p := product_rate G h hw 1 (by decide) (root G a) (root_unit G a)
    (show 0 ≤ 2*√(loss G a) by positivity)
    (by push_cast; linarith [root_mean G h a,sqrt_nonneg (loss G a)])
  refine p.trans_eq ?_
  have kp := h.kp
  rw [show 2*log k*(2*√(loss G a))=4*log k*√(loss G a) by ring,K]
  field_simp

theorem joint_rate (a b : Fin k) (hab : a ≠ b) (f : G.D × G.X → ℝ)
    (hf : ∀ z, 1-P G b z ≤ f z) (hu : ∀ z, f z ≤ 1) {e : ℝ} (he : 0 ≤ e)
    (hm : (k:ℝ)*avg G.joint f ≤ k-r G+e) :
    E G d (fun s => √(A G a s) * product G f s / Z₀ h.hk G s) ≤
      6 * K G a * exp (2*log k*e) / (k:ℝ)^3 := by
  have unit (z) : root G a z * f z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (root_unit G a z).1 ((sub_nonneg.mpr (P_unit G b z).2).trans (hf z)),
      (mul_le_of_le_one_right (root_unit G a z).1 (hu z)).trans (root_unit G a z).2⟩
  have bd := product_rate G h hw 2 (by decide) _ unit (show 0 ≤ 2*√(loss G a)+e by positivity)
    (by push_cast; linarith [pair_mean G h a b hab f hf hm])
  simp only [root_prod,product,prod_mul_distrib] at bd ⊢
  refine bd.trans_eq ?_
  have kp := h.kp
  rw [mul_add (2*log k),Real.exp_add,show 2*log k*(2*√(loss G a))=4*log k*√(loss G a) by ring,K]
  field_simp

theorem pair_rate (a b : Fin k) (hab : a ≠ b) :
    E G d (fun s => √(A G a s) * √(A G b s) / Z₀ h.hk G s) ≤
      6 * K G a * K G b / (k:ℝ)^3 := by
  have ub := joint_rate G h hw a b hab _ (root_floor G b) (fun z => (root_unit G b z).2)
    (show 0 ≤ 2*√(loss G b) by positivity)
    (by linarith [root_mean G h b,sqrt_nonneg (loss G b)])
  simp_rw [root_prod G b]
  rwa [show 2*log k*(2*√(loss G b))=4*log k*√(loss G b) by ring] at ub

theorem mixed_rate (a b : Fin k) (hab : a ≠ b) :
    E G d (fun s => √(A G a s) * A G b s / Z₀ h.hk G s) ≤
      6 * K G a / (k:ℝ)^3 := by
  have ub := joint_rate G h hw a b hab (fun z => 1-P G b z) (fun _ => le_rfl)
    (fun z => sub_le_self _ (P_unit G b z).1) (le_refl (0:ℝ))
    (by rw [avg_sub,avg_const,avg_P,r]; linarith)
  simpa only [mul_zero,exp_zero,mul_one,A] using ub

#print axioms pair_rate
#print axioms mixed_rate

end Cross
end Response.ERLower.Mixed
