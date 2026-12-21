module

public import ERReverseHalf
@[expose] public section

/-! A change of reverse letter. Both terms retain the original
reverse half mass. This permits uniform bounds even when supported
letters have arbitrarily small conditional probabilities. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

theorem rate_lip (P : ER.Law) (i : Option (Fin k)) (x t : UnitInterval) :
    |rate hk P i x - rate hk P i t| ≤ 8 * |x.val-t.val| * letterProb hk P i := by
  rw [rate,rate,letterProb,← integral_sub (tilted_integrable hk _ _ _)
    (tilted_integrable hk _ _ _),← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((tilted_integrable hk _ _ _).sub (tilted_integrable hk _ _ _)).abs
    ((letter_int hk P i).const_mul _) ?_)
  intro y
  have swap (u : UnitInterval) : Reverse.inv k u.val y.val = Reverse.inv k y.val u.val := by
    unfold Reverse.inv ER.q
    rw [mul_comm]
  dsimp only [tilted]
  rw [← mul_sub,swap,swap,abs_mul,abs_of_nonneg ((theta hk y).nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (Reverse.inv_diff hk y.property x.property t.property)
    ((theta hk y).nonneg _)

theorem anchor_change (a b : Letters hd hk H) (same : a.val.1 = b.val.1) :
    ∃ c, Anchored hk H.ν H.U a.val b.val c (24 * halfMass hk H a.val.2) := by
  let p := letterProb hk (H.U a.val.2.1) a.val.2.2
  have nn : 0 ≤ p := letter_nn hk _ _
  rw [halfMass,mul_left_comm]
  apply choose_anchor hd hk H a b same (by positivity)
  intro x t
  let r := rate hk (H.U a.val.2.1) a.val.2.2
  let s := rate hk (H.U b.val.2.1) b.val.2.2
  let q := letterProb hk (H.U b.val.2.1) b.val.2.2
  let z := r t / s t
  have h : 0 < s t := (live_parts hd hk H b t).2.2
  have hz : 0 ≤ z := div_nonneg (rate_nonneg hk _ _ _) h.le
  have he : z * s t = r t := div_mul_cancel₀ _ h.ne'
  have cmp : z * q ≤ 2*p :=
    (mul_le_mul_of_nonneg_left (rate_bounds hk _ _ t).1 hz).trans (he.le.trans (rate_bounds hk _ _ t).2)
  change |r x - z * s x| ≤ 24 * p * |x.val-t.val|
  rw [show r x - z*s x = (r x - r t) - z*(s x-s t) by linarith only [he]]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hz]
  refine (add_le_add (rate_lip hk _ _ x t)
    (mul_le_mul_of_nonneg_left (rate_lip hk _ _ x t) hz)).trans ?_
  change _ * p + z * (_ * q) ≤ _
  linarith only [mul_le_mul_of_nonneg_right cmp (abs_nonneg (x.val-t.val))]

#print axioms anchor_change
end Response.ERLower.WordKernel
