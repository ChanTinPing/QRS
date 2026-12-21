module

public import Response.SATSign.Interval
public import Mathlib.Analysis.Convex.Function
@[expose] public section

/-! Fixed-face interpolation for a semiconvex score. Other coordinates can
remain arbitrary, as long as both bounds use the same box. -/
namespace Response.SATSign

theorem face_chord {f : ℝ → ℝ} {a z c u : ℝ}
    (haz : a ≤ z) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hc : ConvexOn ℝ (Set.Icc a z) (fun x => f x + c*x^2/2)) :
    f ((1-u)*a+u*z) ≤ (1-u)*f a + u*f z + c*(z-a)^2/2*u*(1-u) := by
  have ha : a ∈ Set.Icc a z := ⟨le_rfl,haz⟩
  have hz : z ∈ Set.Icc a z := ⟨haz,le_rfl⟩
  have h0 : 0 ≤ 1-u := by linarith
  have h1 : 1-u+u=1 := by ring
  have h := hc.2 ha hz h0 hu h1
  simp only [smul_eq_mul] at h
  linarith

/-- If the lower face already pays the curvature allowance, both face
bounds imply the upper face's bound throughout the common box. -/
theorem face_pay_left {f : ℝ → ℝ} {a z c u b : ℝ}
    (haz : a ≤ z) (hu : 0 ≤ u) (hu' : u ≤ 1) (hc0 : 0 ≤ c)
    (hc : ConvexOn ℝ (Set.Icc a z) (fun x => f x + c*x^2/2))
    (ha : f a ≤ b - c*(z-a)^2/2) (hz : f z ≤ b) :
    f ((1-u)*a+u*z) ≤ b := by
  have h0 : 0 ≤ 1-u := by linarith
  have h1 := mul_le_mul_of_nonneg_left ha h0
  have h2 := mul_le_mul_of_nonneg_left hz hu
  have hg : 0 ≤ c*(z-a)^2/2 := by positivity
  have he := mul_le_mul_of_nonneg_right hu' (mul_nonneg hg h0)
  have hh := face_chord haz hu hu' hc
  linarith

/-- The symmetric use of the extra allowance on the upper face. -/
theorem face_pay_right {f : ℝ → ℝ} {a z c u b : ℝ}
    (haz : a ≤ z) (hu : 0 ≤ u) (hu' : u ≤ 1) (hc0 : 0 ≤ c)
    (hc : ConvexOn ℝ (Set.Icc a z) (fun x => f x + c*x^2/2))
    (ha : f a ≤ b) (hz : f z ≤ b - c*(z-a)^2/2) :
    f ((1-u)*a+u*z) ≤ b := by
  have h0 : 0 ≤ 1-u := by linarith
  have h1 := mul_le_mul_of_nonneg_left ha h0
  have h2 := mul_le_mul_of_nonneg_left hz hu
  have hg : 0 ≤ c*(z-a)^2/2 := by positivity
  have he := mul_le_mul_of_nonneg_left (show 1-u ≤ 1 by linarith) (mul_nonneg hg hu)
  have hh := face_chord haz hu hu' hc
  linarith

/-- The same conclusions for all points, not just an explicitly given barycenter. -/
theorem face_interval {f : ℝ → ℝ} {a z c b x : ℝ}
    (hx : x ∈ Set.Icc a z) (hc0 : 0 ≤ c) (hc : ConvexOn ℝ (Set.Icc a z)
       (fun x => f x + c*x^2/2))
    (hb : (f a ≤ b - c*(z-a)^2/2 ∧ f z ≤ b) ∨
      (f a ≤ b ∧ f z ≤ b - c*(z-a)^2/2)) :
    f x ≤ b := by
  have haz := hx.1.trans hx.2
  by_cases he : a = z
  · have h : x = a := le_antisymm (he ▸ hx.2) hx.1
    rw [h]
    rcases hb with hh|hh
    · simpa [he] using hh.1
    · exact hh.1
  have hdz : 0 < z-a := sub_pos.mpr (lt_of_le_of_ne haz he)
  let u := (x-a)/(z-a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.1) hdz.le
  have hu' : u ≤ 1 := (div_le_one hdz).mpr (sub_le_sub_right hx.2 a)
  have hn : u*(z-a)=x-a := div_mul_cancel₀ _ hdz.ne'
  have heq : (1-u)*a+u*z=x := by linarith
  rw [← heq]
  rcases hb with h|h
  · exact face_pay_left haz hu hu' hc0 hc h.1 h.2
  · exact face_pay_right haz hu hu' hc0 hc h.1 h.2

end Response.SATSign
