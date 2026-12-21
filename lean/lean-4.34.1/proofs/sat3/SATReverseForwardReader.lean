module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Response.SATModel.ReverseReport
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two forward copies coupled through exactly the same readout, not
necessarily independent. Equal marginal approximation errors may be
substituted on the right. -/
theorem common_reader_distance (μ : Measure Ω) (x y r : Ω → ℝ)
    (hx : Integrable (fun ω => x ω-r ω) μ)
    (hy : Integrable (fun ω => y ω-r ω) μ) :
    (∫ ω, |x ω-y ω| ∂μ) ≤ (∫ ω, |x ω-r ω| ∂μ)+(∫ ω, |y ω-r ω| ∂μ) := by
  have hxy : Integrable (fun ω => x ω-y ω) μ := by
    convert hx.sub hy using 1
    funext ω
    simp only [Pi.sub_apply]
    ring
  have hs : ∫ ω, |x ω-r ω| + |y ω-r ω| ∂μ =
      (∫ ω, |x ω-r ω| ∂μ)+(∫ ω, |y ω-r ω| ∂μ) := integral_add hx.abs hy.abs
  rw [← hs]
  exact integral_mono hxy.abs (hx.abs.add hy.abs) fun ω => by
    have he := abs_sub_le (x ω) (r ω) (y ω)
    rw [abs_sub_comm (r ω) (y ω)] at he
    exact he

private theorem cut_scalar {w d K : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hK : 0 < K) : w*d^2 ≤ K*d + K⁻¹*w^2 := by
  have hd2 : d^2 ≤ d := by nlinarith only [mul_nonneg hd (sub_nonneg.mpr hd1)]
  have hd3 : d^2 ≤ 1 := hd2.trans hd1
  rcases le_total w K with h|h
  · have he : w*d^2 ≤ K*d :=
      (mul_le_mul_of_nonneg_right h (sq_nonneg d)).trans (mul_le_mul_of_nonneg_left hd2 hK.le)
    exact he.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hK.le) (sq_nonneg w)))
  · have ht : w ≤ K⁻¹*w^2 := by
      rw [← div_eq_inv_mul,le_div_iff₀ hK]
      nlinarith only [mul_le_mul_of_nonneg_right h hw]
    exact (mul_le_of_le_one_right hw hd3).trans (ht.trans
      (le_add_of_nonneg_left (mul_nonneg hK.le hd)))

/-- A cutoff for the actual forward cavity discrepancy. This bounds
the weighted square by a first-order reader error plus the second moment
of the fee divided by the cutoff. -/
theorem weighted_reader_cut (μ : Measure Ω) (w d : Ω → ℝ)
    (hw : Integrable w μ) (hd : Integrable d μ) (hw2 : Integrable (fun ω => (w ω)^2) μ)
    (h : ∀ᵐ ω ∂μ, 0 ≤ w ω ∧ 0 ≤ d ω ∧ d ω ≤ 1) {K : ℝ} (hK : 0 < K) :
    (∫ ω, w ω*(d ω)^2 ∂μ) ≤
      K*(∫ ω, d ω ∂μ)+K⁻¹*(∫ ω, (w ω)^2 ∂μ) := by
  have hV : Integrable (fun ω => K*d ω+K⁻¹*(w ω)^2) μ :=
    (hd.const_mul K).add (hw2.const_mul K⁻¹)
  have hM : AEStronglyMeasurable (fun ω => w ω*(d ω)^2) μ :=
    hw.aestronglyMeasurable.mul (hd.aestronglyMeasurable.pow 2)
  have hh : ∀ᵐ ω ∂μ, 0 ≤ w ω*(d ω)^2 ∧ w ω*(d ω)^2 ≤ K*d ω+K⁻¹*(w ω)^2 := by
    filter_upwards [h] with ω hω
    exact ⟨mul_nonneg hω.1 (sq_nonneg _),cut_scalar hω.1 hω.2.1 hω.2.2 hK⟩
  have hI : Integrable (fun ω => w ω*(d ω)^2) μ := hV.mono' hM (by
    filter_upwards [hh] with ω hω
    simpa only [Real.norm_eq_abs,abs_of_nonneg hω.1] using hω.2)
  have hB := integral_mono_ae hI hV (hh.mono fun _ hω=>hω.2)
  rw [integral_add (hd.const_mul K) (hw2.const_mul K⁻¹),integral_const_mul,integral_const_mul] at hB
  exact hB

/-- The degree or report indexing may change with depth; it suffices
to give the actual coupled discrepancy, a vanishing reader error, and a
uniform positive-mass second-moment budget. -/
theorem weighted_reader_vanishes (μ : ℕ → Measure Ω) (w d : ℕ → Ω → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hw : ∀ n, Integrable (w n) (μ n))
    (hd : ∀ n, Integrable (d n) (μ n))
    (hw2 : ∀ n, Integrable (fun ω => (w n ω)^2) (μ n))
    (h : ∀ n, ∀ᵐ ω ∂μ n, 0 ≤ w n ω ∧ 0 ≤ d n ω ∧ d n ω ≤ 1)
    (hm : ∀ n,(∫ ω, (w n ω)^2 ∂μ n) ≤ M)
    (hr : Tendsto (fun n => ∫ ω, d n ω ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, w n ω*(d n ω)^2 ∂μ n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (integral_nonneg_of_ae (by
      filter_upwards [h n] with ω hω
      exact mul_nonneg hω.1 (sq_nonneg _)))
  · intro b hb
    let K := 2*M/b+1
    have hK : 0 < K := by dsimp [K]; positivity
    have htail : K⁻¹*M < b/2 := by
      rw [←div_eq_inv_mul,div_lt_iff₀ hK]
      have he : (b/2)*K = M+b/2 := by
        dsimp [K]
        field_simp [hb.ne']
      rw [he]
      linarith
    have hδ : 0 < b/(2*K) := div_pos hb (mul_pos (by norm_num) hK)
    filter_upwards [(tendsto_order.1 hr).2 _ hδ] with n hn
    have hcut := weighted_reader_cut (μ n) (w n) (d n) (hw n) (hd n) (hw2 n) (h n) hK
    have he : K * (b/(2*K)) = b/2 := by field_simp [hK.ne']
    have hrn := mul_lt_mul_of_pos_left hn hK
    rw [he] at hrn
    have hmt := mul_le_mul_of_nonneg_left (hm n) (inv_nonneg.mpr hK.le)
    linarith only [hcut,hrn,hmt,htail]

end
end Response.SATModel.ReverseReport

#print axioms Response.SATModel.ReverseReport.weighted_reader_vanishes
