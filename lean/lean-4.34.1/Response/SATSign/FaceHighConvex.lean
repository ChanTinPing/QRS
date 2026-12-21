module

public import Response.SATSign.FaceHighOuter
@[expose] public section

namespace Response.SATSign
open Set Finset MeasureTheory

private theorem inv_chord {u v a b : ℝ}
    (hu : 0<u) (hv : 0<v) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    1/(a*u+b*v)≤a*(1/u)+b*(1/v) := by
  have hw : 0<a*u+b*v := by
    rcases lt_or_eq_of_le ha with he | he
    · positivity
    · have hb' : b=1 := by linarith
      simpa [← he,hb'] using hv
  have he : a*(1/u)+b*(1/v)-1/(a*u+b*v) =
      a*b*(u-v)^2/(u*v*(a*u+b*v)) := by
    field_simp [hu.ne',hv.ne',hw.ne']
    linear_combination (u*v*(a+b+1))*hab
  linarith only [he,show 0≤a*b*(u-v)^2/(u*v*(a*u+b*v)) by positivity]

theorem highReciprocal_convex {x y c : ℝ} (hx : 0≤x) (hy : y≤1)
    (hpos : ∀ t∈Icc x y,0<c+Real.sqrt (1-t)) :
    ConvexOn ℝ (Icc x y) (fun z=>1/(c+Real.sqrt (1-z))) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro u hu v hv a b ha hb hab
  simp only [smul_eq_mul]
  have hw := (convex_Icc x y) hu hv ha hb hab
  simp only [smul_eq_mul] at hw
  have hu' := hpos u hu
  have hv' := hpos v hv
  have huw : 0<a*(c+Real.sqrt (1-u))+b*(c+Real.sqrt (1-v)) := by
    rcases lt_or_eq_of_le ha with he | he
    · positivity
    · have hb' : b=1 := by linarith
      simpa [← he,hb'] using hv'
  have hS := sqrt_complement_concave.2 (show u∈Icc (0:ℝ) 1 from ⟨hx.trans hu.1,hu.2.trans hy⟩)
    (show v∈Icc (0:ℝ) 1 from ⟨hx.trans hv.1,hv.2.trans hy⟩) ha hb hab
  simp only [smul_eq_mul] at hS
  have hden : a*(c+Real.sqrt (1-u))+b*(c+Real.sqrt (1-v))≤c+Real.sqrt (1-(a*u+b*v)) := by
    linarith only [hS,congrArg (·*c) hab]
  exact (one_div_le_one_div_of_le huw hden).trans (inv_chord hu' hv' ha hb hab)

theorem highPositivePoly_convex {ι : Type*} (I : Finset ι) (w : ι→ℝ) (n : ι→ℕ)
    {x y : ℝ} (hx : 0≤x) (hw : ∀ i∈I,0≤w i) :
    ConvexOn ℝ (Icc x y) (highPoly I w n) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro u hu v hv a b ha hb hab
  simp only [highPoly,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have H := (convexOn_pow (n i)).2 (show u∈Ici (0:ℝ) from hx.trans hu.1)
    (show v∈Ici (0:ℝ) from hx.trans hv.1) ha hb hab
  simp only [smul_eq_mul] at H
  convert (mul_le_mul_of_nonneg_left H (hw i hi)) using 1
  ring

/-- Each value of the continuous inner mesh parameter is separately convex
in the prior coordinate. No existence or continuity of a maximizer needed. -/
theorem highFirst_convex {ι : Type*} (I : Finset ι) (g : ι→ℝ) (n t : ι→ℕ)
    {R x y v : ℝ} (hR : 0≤R) (hx : 0≤x) (hy : y<1) (hv : v∈Icc (0:ℝ) 1) :
    ConvexOn ℝ (Icc x y) (fun z => highMesh (highPressure R z)
      (fun i=>max (g i) 0*z^(t i)) n I v) := by
  have hq : ∀ z∈Icc x y,0+(Real.sqrt (1-z))>0 := by
    intro z hz
    rw [zero_add]
    exact Real.sqrt_pos.2 (sub_pos.2 (hz.2.trans_lt hy))
  have h₁ := highReciprocal_convex hx hy.le hq
  have h₂ := highPositivePoly_convex I (fun i=>max (g i) 0*(1-v^2)^(n i)) t (y:=y) hx
    (fun i _ => mul_nonneg (le_max_right _ _) (pow_nonneg (by nlinarith only [hv.1,hv.2,mul_nonneg hv.1 (sub_nonneg.2 hv.2)]) _))
  refine ⟨convex_Icc _ _,?_⟩
  intro u hu w hw a b ha hb hab
  have hf := h₁.2 hu hw ha hb hab
  have hg := h₂.2 hu hw ha hb hab
  simp only [smul_eq_mul,zero_add] at hf hg ⊢
  have hz := mul_le_mul_of_nonneg_left hf (show 0≤R*(v/(1+v)) from mul_nonneg hR (div_nonneg hv.1 (by linarith [hv.1])))
  have H (z : ℝ) : highMesh (highPressure R z) (fun i=>max (g i) 0*z^(t i)) n I v =
      R*(v/(1+v))*(1/Real.sqrt (1-z)) +
        highPoly I (fun i=>max (g i) 0*(1-v^2)^(n i)) t z := by
    unfold highMesh highPressure highPoly
    rw [show R / Real.sqrt (1-z)*(v/(1+v))=R*(v/(1+v))*(1/Real.sqrt (1-z)) by ring]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [H]
  linarith only [hg,hz]

theorem highSecond_convex {ι : Type*} (I : Finset ι) (g : ι→ℝ) (t : ι→ℕ)
    {R x y : ℝ} (hR : 0≤R) (hx : 0≤x) (hy : y≤1) :
    ConvexOn ℝ (Icc x y)
      (fun z => R/(1+Real.sqrt (1-z))+highPoly I (fun i=>max (g i) 0) t z) := by
  have h₁ := highReciprocal_convex hx hy (c:=1) (fun z _=>by positivity)
  have h₂ := highPositivePoly_convex I (fun i=>max (g i) 0) t (y:=y) hx (fun i _=>le_max_right _ _)
  refine ⟨convex_Icc _ _,?_⟩
  intro u hu v hv a b ha hb hab
  have hf := h₁.2 hu hv ha hb hab
  have hg := h₂.2 hu hv ha hb hab
  simp only [smul_eq_mul] at hf hg ⊢
  have hz := mul_le_mul_of_nonneg_left hf hR
  simp only [div_eq_mul_inv,one_mul] at hz ⊢
  linarith only [hg,hz]

/-- A mesh node can use any actual upper bound on the continuous inner
price. The nonterminal cell uses the same price on both endpoints. -/
theorem highOuter_first {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (g : ι→ℝ) (n t : ι→ℕ) (w : κ→ℝ) (d : κ→ℕ)
    {R x y z L U : ℝ} (hR : 0≤R) (hx : 0≤x) (hxy : x≤y) (hy : y<1) (hz : z∈Icc x y)
    (hL : ∀ v∈Icc (0:ℝ) 1,
        highMesh (highPressure R x) (fun i=>max (g i) 0*x^(t i)) n I v≤L)
    (hU : ∀ v∈Icc (0:ℝ) 1,
        highMesh (highPressure R y) (fun i=>max (g i) 0*y^(t i)) n I v≤U)
    {v : ℝ} (hv : v∈Icc (0:ℝ) 1) :
    highMesh (highPressure R z) (fun i=>max (g i) 0*z^(t i)) n I v - highPoly J w d z ≤
      max (L-highPoly J w d x) (U-highPoly J w d y)+(y-x)^2/8*highCurvature J w d y :=
  highOuter_cell J w d hx hxy hz (highFirst_convex I g n t hR hx hy hv) (hL v hv) (hU v hv)

/-- Price 2 remains admissible on a terminal mesh cell ending at 1. -/
theorem highOuter_second {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (g : ι→ℝ) (t : ι→ℕ) (w : κ→ℝ) (d : κ→ℕ)
    {R x y z L U : ℝ} (hR : 0≤R) (hx : 0≤x) (hxy : x≤y) (hy : y≤1) (hz : z∈Icc x y)
    (hL : R/(1+Real.sqrt (1-x))+highPoly I (fun i=>max (g i) 0) t x≤L)
    (hU : R/(1+Real.sqrt (1-y))+highPoly I (fun i=>max (g i) 0) t y≤U) :
    R/(1+Real.sqrt (1-z))+highPoly I (fun i=>max (g i) 0) t z-highPoly J w d z ≤
      max (L-highPoly J w d x) (U-highPoly J w d y)+(y-x)^2/8*highCurvature J w d y :=
  highOuter_cell J w d hx hxy hz (highSecond_convex I g t hR hx hy) hL hU

end Response.SATSign
