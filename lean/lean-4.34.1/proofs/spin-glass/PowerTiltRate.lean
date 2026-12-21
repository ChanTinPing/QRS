module

public import PowerTiltIBP
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
@[expose] public section

/-! # Integration of the barrier inequality -/

namespace PowerTilt.Smooth
open MeasureTheory Filter Topology Real GaussianPairLaw SignedProof
open FiniteField (std)
noncomputable section

variable {I : Type} [Fintype I] (m : Smooth I)

def main (r : ℝ) (x : Space I) := df (m.Z r x) * (r * scale r ^ 3 * m.mean r x)

theorem main_int (r : ℝ) : Integrable (m.main r) (std I) := by
  have h : Measurable (m.main r) :=
    (continuous_df.measurable.comp (m.Z_meas r)).mul (measurable_const.mul (m.mean_meas r))
  apply Integrable.of_bound h.aestronglyMeasurable |r * scale r ^ 3|
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, main, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (df_bound (m.Z_nonneg r x))).trans ?_
  rw [abs_mul, abs_of_nonneg (m.mean_range r x).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (m.mean_range r x).2

theorem integrate_left (r : ℝ) {g : Space I → ℝ} (hi : Integrable g (std I)) :
    Integrable (fun z => g z.1) (law r) ∧
    (∫ z, g z.1 ∂law r) = ∫ x, g x ∂std I := by
  have hm : MeasurePreserving (@Prod.fst (Space I) (Space I)) (law r) (std I) :=
    ⟨measurable_fst, fst_law r⟩
  refine ⟨hm.integrable_comp_of_integrable hi, ?_⟩
  have he := integral_map hm.measurable.aemeasurable
    (f := g) (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  rw [hm.map_eq] at he
  exact he.symm

theorem H_law [DecidableEq I] {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt m.H (∫ z, m.main r z.1 + scale r * m.K r z ∂law r) r := by
  have hh : Integrable (fun x => df (m.Z r x) * m.T r x) (std I) := by
    have h := (m.L_int r).integral_prod_left
    simpa only [mul_comm] using (show Integrable (fun x => m.T r x * df (m.Z r x)) (std I) from
      h.mul_bdd (continuous_df.measurable.comp (m.Z_meas r)).aestronglyMeasurable
      (c := 1) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact df_bound (m.Z_nonneg _ _)))
  have he : m.P r = fun x => m.main r x + scale r * (df (m.Z r x) * m.T r x) := by
    funext x; unfold P main; ring
  refine (m.H_deriv hr).congr_deriv ?_
  obtain ⟨h₁,h₂⟩ := integrate_left r (m.main_int r)
  rw [he, integral_add (m.main_int r) (hh.const_mul _), integral_const_mul, m.T_ibp hr,
    integral_add h₁ ((m.K_int r).const_mul _), integral_const_mul, h₂]

theorem differential [DecidableEq I] {r c : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1/2) (hl : ∀ x, c ≤ m.Z r x) :
    deriv m.H r ≤ (-(c/10) * r * scale r ^ 2) * m.H r := by
  obtain ⟨hi,he⟩ := integrate_left r (m.f_int r)
  rw [(m.H_law hr).deriv, H, ← he, ← integral_const_mul]
  refine integral_mono ((integrate_left r (m.main_int r)).1.add ((m.K_int r).const_mul _))
    (hi.const_mul _) (fun z => ?_)
  change m.main r z.1 + scale r * m.K r z ≤ _ * f (m.Z r z.1)
  rw [m.K_eq]
  have hh := mul_le_mul_of_nonneg_left
    (drift hc hc' (hl z.1) (m.D_dot r z.1 z.2))
    (mul_nonneg hr.1.le (sq_nonneg (scale r)))
  unfold main Z
  unfold Z at hh
  linarith only [hh]

theorem H_power [DecidableEq I] {t c : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1/2) (hl : ∀ r ∈ Set.Ioo (0:ℝ) t, ∀ x, c ≤ m.Z r x) :
    m.H t ≤ scale t ^ (-(c/10)) := by
  let W (r : ℝ) := m.H r * scale r ^ (c/10)
  have hsub : Set.Icc 0 t ⊆ Set.Ico (0:ℝ) 1 := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have hd (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) t) :
      HasDerivAt W ((deriv m.H r + (c/10) * r * scale r ^ 2 * m.H r) * scale r ^ (c/10)) r := by
    have hr' : r ∈ Set.Ioo (0:ℝ) 1 := ⟨hr.1,hr.2.trans ht.2⟩
    have hp := scale_pos (Set.Ioo_subset_Ico_self hr')
    refine (((m.H_deriv hr').differentiableAt.hasDerivAt).mul
      ((scale_deriv hr').rpow_const (p := c/10) (Or.inl hp.ne'))).congr_deriv ?_
    rw [Real.rpow_sub_one hp.ne']
    field_simp
  have hanti : AntitoneOn W (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · intro r hr
      have hs : ContinuousAt scale r := by
        have hr' := hsub hr
        exact ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt).inv₀
          (sqrt_pos.mpr (show 0 < 1-r^2 by nlinarith [hr'.1,hr'.2])).ne'
      exact ((m.H_cont (hsub hr)).mul (hs.rpow_const
        (Or.inl (scale_pos (hsub hr)).ne'))).continuousWithinAt
    · rw [interior_Icc]
      exact fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(hd r hr).deriv]
      have hr' : r ∈ Set.Ioo (0:ℝ) 1 := ⟨hr.1,hr.2.trans ht.2⟩
      exact mul_nonpos_of_nonpos_of_nonneg
        (by linarith [m.differential hr' hc hc' (hl r hr)])
        (Real.rpow_nonneg (scale_pos (Set.Ioo_subset_Ico_self hr')).le _)
  have hh := hanti (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
  have hp := scale_pos ht
  rw [Real.rpow_neg hp.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
  exact hh.trans (by simpa only [W, show scale 0 = 1 by simp [scale], Real.one_rpow, mul_one]
    using (m.H_le 0))

end
end PowerTilt.Smooth
