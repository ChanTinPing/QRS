module

public import BookJointSurvivalCavity
public import BookJointSurvivalOperator
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section

/-! Uniform continuation of a strictly improving small-ball estimate. -/

namespace JSP960.BookJointSurvival
open MeasureTheory Set

/-- A first-exit argument that uses only continuity and the strict
improvement of the same norm on the stopped time interval. -/
theorem continuous_first_exit_bound {f : ℝ → ℝ} (hf : Continuous f)
    {r a S : ℝ} (h0 : f 0 < r) (ha : a < r)
    (hin : ∀ t ∈ Icc 0 S, (∀ s ∈ Icc 0 t, f s ≤ r) → f t ≤ a) :
    ∀ t ∈ Icc 0 S, f t ≤ a := by
  intro t ht
  apply hin t ht
  intro u hu
  by_contra! hbad
  have hHit (x : ℝ) (hx : x ∈ Icc 0 t) (hfx : r ≤ f x) :
      ∃ y ∈ Icc 0 x, f y = r :=
    intermediate_value_Icc hx.1 hf.continuousOn ⟨h0.le,hfx⟩
  let E : Set ℝ := Icc 0 t ∩ {x | f x = r}
  have hC : IsCompact E := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨y,hy,hyEq⟩ := hHit u ⟨hu.1,hu.2⟩ hbad.le
  obtain ⟨m,hm⟩ := hC.exists_isLeast ⟨y,⟨hy.1,hy.2.trans hu.2⟩,hyEq⟩
  have hm0 : m ∈ Icc 0 t := hm.1.1
  have hmEq : f m = r := hm.1.2
  have hBefore : ∀ s ∈ Icc 0 m, f s ≤ r := by
    intro s hs
    by_contra! hS
    obtain ⟨z,hz,hzEq⟩ := hHit s ⟨hs.1,hs.2.trans hm0.2⟩ hS.le
    have hmz := hm.2 (show z ∈ E from ⟨⟨hz.1,hz.2.trans (hs.2.trans hm0.2)⟩,hzEq⟩)
    have hEq : s = m := le_antisymm hs.2 (hmz.trans hz.2)
    rw [hEq,hmEq] at hS
    exact lt_irrefl _ hS
  have hImproved := hin m ⟨hm0.1,hm0.2.trans ht.2⟩ hBefore
  linarith

/-- The directed I message is an actual time integral: on the stopped
small ball its magnitude is at most 8s/h, not merely the ball radius. -/
theorem directed_incidence_on_small_ball {x y a b : ℝ → ℝ} {h r t : ℝ}
    (hh : 0 < h) (ht : 0 ≤ t) (hr : r ≤ 1/4)
    (hScope : ∀ s ∈ Icc 0 t, |x s| ≤ r ∧ |y s| ≤ r ∧ |a s| ≤ r ∧ |b s| ≤ r)
    (hI : IntervalIntegrable (fun s => cavityChildWeight (x s) (y s) (a s) (b s) / h)
      volume 0 t) :
    let I := ∫ s in (0 : ℝ)..t, cavityChildWeight (x s) (y s) (a s) (b s) / h
    0 ≤ I ∧ I ≤ 8*t/h := by
  dsimp only
  have hbnd : ∀ s ∈ Icc 0 t,
      0 ≤ cavityChildWeight (x s) (y s) (a s) (b s) ∧
        cavityChildWeight (x s) (y s) (a s) (b s) ≤ 8 := by
    intro s hs
    obtain ⟨hx,hy,ha,hb⟩ := hScope s hs
    exact cavityChild_weight_bounded hr hx hy ha hb
  constructor
  · exact intervalIntegral.integral_nonneg ht (fun s hs =>
      div_nonneg (hbnd s hs).1 hh.le)
  · have hB := intervalIntegral.integral_mono_on ht hI intervalIntegrable_const
      (fun s hs => div_le_div_of_nonneg_right (hbnd s hs).2 hh.le)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hB
    convert hB using 1
    ring

/-- The paired scanner envelope has the exact logarithmic integrated
time budget. The square-root expression is not approximated here. -/
theorem private_time_budget (h : ℝ) (hh : 0 < h) :
    (∫ s in (0 : ℝ)..1, ((Real.sqrt (1+2*h*s))⁻¹)^2) =
      Real.log (1+2*h)/(2*h) := by
  let f : ℝ → ℝ := fun s => (1+2*h*s)⁻¹
  let H : ℝ → ℝ := fun s => Real.log (1+2*h*s)/(2*h)
  have hPos (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) : 0 < 1+2*h*s := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hs
    have h0 := hs.1
    positivity
  have hDeriv (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) : HasDerivAt H (f s) s := by
    have hDen : (2*h : ℝ) ≠ 0 := by positivity
    have hL : HasDerivAt (fun x : ℝ => 1+2*h*x) (2*h) s := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id s).const_mul (2*h)).const_add 1)
    have hm := (hL.log (ne_of_gt (hPos s hs))).div_const (2*h)
    convert hm using 1
    dsimp [f]
    field_simp [hDen,ne_of_gt (hPos s hs)]
  have hf : ContinuousOn f (uIcc (0:ℝ) 1) := by
    exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.inv₀
      (fun s hs => ne_of_gt (hPos s hs))
  calc
    _ = ∫ s in (0 : ℝ)..1, f s := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp [f]
      rw [inv_pow,Real.sq_sqrt (hPos s hs).le]
    _ = H 1 - H 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hf.intervalIntegrable
    _ = _ := by simp [H]

end JSP960.BookJointSurvival

