module

public import ERMixSelf
@[expose] public section

/-! A single application of the lower bound for the inverse
normalization suffices for the marked entropy loss, including ties. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)

theorem mark_nn (a : Fin k) (s : Sample G) : 0 ≤ marks G (loss G a) s :=
  sum_nonneg fun _ _ => loss_nn G a _

theorem mark_log (a : Fin k) (s : Sample G) (ha : A G a s ≠ 0) :
    marks G (loss G a) s = -log (A G a s) := by
  unfold A product at ha ⊢
  rw [Real.log_prod (prod_ne_zero_iff.mp ha)]
  simp only [marks,loss,sum_neg_distrib]

theorem tie_product (a b : Fin k) (s : Sample G) :
    product G (jointRel G a b) s = AA G a b s / A₀ G s := by
  simp only [product,jointRel,AA,A₀,prod_div_distrib]

include w
theorem tie_mark (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) (a b : Fin k) :
    E G d (fun s => product G (jointRel G a b) s * marks G (loss G a) s) ≤
      d * (2 * (deficit G a / k)) * (2/(k:ℝ)^2) := by
  rw [E_mark]
  have e : avg G.joint (fun z => jointRel G a b z * loss G a z) ≤ 2 * (deficit G a / k) := by
    rw [deficit_eq,mul_div_cancel_left₀ _ w.kp.ne',←Probe.scale]
    apply Probe.mono
    intro z
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (loss_nn G a z)
    rw [jointRel,div_le_iff₀ (p_survive G w z)]
    exact (sub_le_self _ (P_unit G b z).1).trans
      (by nlinarith [(P_unit G a z).2,p_le_half G w z])
  exact mul_le_mul (mul_le_mul_of_nonneg_left e w.pos.le)
    (star_decay G w hw (jointRel_avg G w a b)) (exp_pos _).le
    (mul_nonneg w.pos.le (mul_nonneg (by norm_num) (div_nonneg (deficit_nn G a) w.kp.le)))

theorem ta_floor (a : Fin k) (s : Sample G) :
    L G a s - ∑ b ∈ univ.erase a, product G (jointRel G a b) s ≤
      (k:ℝ) * Ta w.hk G a s := by
  simp only [L,tie_product,←sum_div,←sub_div]
  have hp := A₀_pos w.hk G s
  refine le_trans (div_le_div_of_nonneg_right
    (show A G a s - ∑ b ∈ univ.erase a, AA G a b s ≤ X G a s by
      linarith only [X_error G a s]) hp.le) ?_
  rw [Ta,←mul_div_assoc,div_le_div_iff₀ hp (Z₀_pos w.hk G s)]
  exact (mul_le_mul_of_nonneg_left (Z₀_le w.hk G s) (X_nonneg G a s)).trans_eq (by ring)

theorem ta_entropy (a : Fin k) (s : Sample G) :
    entropyMass (Ta w.hk G a s) ≤ Ta w.hk G a s * (-log (Z₀ w.hk G s)) -
      Ta w.hk G a s * marks G (loss G a) s := by
  rcases (X_nonneg G a s).eq_or_lt with h|h
  · simp [Ta,←h,entropyMass]
  have l := X_le G a s
  rw [entropyMass,mark_log G a s (h.trans_le l).ne',←mul_sub]
  apply mul_le_mul_of_nonneg_left _ (Ta_nonneg w.hk G a s)
  rw [Ta,Real.log_div h.ne' (Z₀_pos w.hk G s).ne']
  linarith only [log_le_log h l]

#print axioms tie_mark
#print axioms ta_entropy
end Response.ERLower.Mixed
