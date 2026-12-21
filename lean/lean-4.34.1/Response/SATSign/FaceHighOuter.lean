module

public import Response.SATSign.FaceHighGrid
public import Mathlib.Analysis.Convex.Deriv
@[expose] public section

namespace Response.SATSign
open Set Finset

/-- Curvature ceiling for the nonnegative integer power on a positive interval.
The degree convention includes constant and linear terms at zero cost. -/
theorem highMonomial_chord {x y a b : ℝ}
    (hx : 0≤x) (hxy : x≤y) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) (n : ℕ) :
    let z := a*x+b*y
    a*x^n+b*y^n-z^n ≤
      a*b*(y-x)^2/2 * ((n:ℝ)*(↑(n-1:ℕ):ℝ)*y^(n-2)) := by
  let K := (n:ℝ)*(↑(n-1:ℕ):ℝ)*y^(n-2)
  let f := fun t : ℝ => K/2*t^2-t^n
  let d := fun t : ℝ => K*t-(n:ℝ)*t^(n-1)
  have H (t : ℝ) : HasDerivAt f (d t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul (K/2)).sub ((hasDerivAt_id t).pow n) using 1
    · funext x
      simp only [f,Pi.sub_apply,Pi.pow_apply,id_eq]
    · norm_num [d]; ring
  have Hd (t : ℝ) :
      HasDerivAt d (K-(n:ℝ)*(↑(n-1:ℕ):ℝ)*t^(n-2)) t := by
    convert ((hasDerivAt_id t).const_mul K).sub (((hasDerivAt_id t).pow (n-1)).const_mul (n:ℝ)) using 1
    · rfl
    · rw [show n-1-1=n-2 by omega]
      simp only [id_eq,mul_one]
      ring
  have hd : deriv f=d := funext fun t => (H t).deriv
  have hC : ConvexOn ℝ (Icc x y) f := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc x y)
    · exact fun t _ => (H t).differentiableAt.differentiableWithinAt
    · rw [hd]
      exact fun t _ => (Hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [Function.iterate_succ_apply',Function.iterate_one,hd,(Hd t).deriv]
      apply sub_nonneg.2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx.trans ht.1) ht.2 _) (by positivity)
  have h := hC.2 (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) ha hb hab
  simp only [smul_eq_mul] at h
  dsimp [f] at h
  let z := a*x+b*y
  change a*x^n+b*y^n-z^n≤a*b*(y-x)^2/2*K
  have he : K/2*(a*x^2+b*y^2-z^2)=a*b*(y-x)^2/2*K := by
    dsimp [z]
    linear_combination -(K/2*(a*x^2+b*y^2))*hab
  linarith only [h,he]

theorem highMonomial_signed {x y a b w : ℝ}
    (hx : 0≤x) (hxy : x≤y) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) (n : ℕ) :
    let z := a*x+b*y
    w*(a*x^n+b*y^n-z^n) ≤
      a*b*(y-x)^2/2 * (max w 0*(n:ℝ)*(↑(n-1:ℕ):ℝ)*y^(n-2)) := by
  by_cases hw : 0≤w
  · have h := mul_le_mul_of_nonneg_left (highMonomial_chord hx hxy ha hb hab n) hw
    rw [max_eq_left hw]
    convert h using 1; ring
  · have H := (convexOn_pow n).2 (show x∈Ici (0:ℝ) from hx)
       (show y∈Ici (0:ℝ) from hx.trans hxy) ha hb hab
    simp only [smul_eq_mul] at H
    rw [max_eq_right (le_of_not_ge hw)]
    simp only [zero_mul,mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hw) (sub_nonneg.2 H)

variable {ι : Type*}

def highPoly (I : Finset ι) (w : ι→ℝ) (n : ι→ℕ) (z : ℝ) : ℝ :=
  ∑ i∈I,w i*z^(n i)

def highCurvature (I : Finset ι) (w : ι→ℝ) (n : ι→ℕ) (y : ℝ) : ℝ :=
  ∑ i∈I,max (w i) 0*(n i:ℝ)*(↑(n i-1:ℕ):ℝ)*y^(n i-2)

theorem highPoly_chord (I : Finset ι) (w : ι→ℝ) (n : ι→ℕ)
    {x y a b : ℝ} (hx : 0≤x) (hxy : x≤y) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    a*highPoly I w n x+b*highPoly I w n y-highPoly I w n (a*x+b*y) ≤
      a*b*(y-x)^2/2 * highCurvature I w n y := by
  unfold highPoly highCurvature
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  convert highMonomial_signed (w:=w i) hx hxy ha hb hab (n i) using 1; ring

/-- Price for a closed mesh cell. One convex price must be used at BOTH
endpoints. Taking the minimum of two prices BEFORE this chord is unsound. -/
theorem highOuter_cell (I : Finset ι) (w : ι→ℝ) (n : ι→ℕ)
    {G : ℝ→ℝ} {x y z L U : ℝ} (hx : 0≤x) (hxy : x≤y) (hz : z∈Icc x y)
    (hG : ConvexOn ℝ (Icc x y) G) (hL : G x≤L) (hU : G y≤U) :
    G z-highPoly I w n z ≤
      max (L-highPoly I w n x) (U-highPoly I w n y)+(y-x)^2/8*highCurvature I w n y := by
  rcases eq_or_lt_of_le hxy with he | hp
  · have hzx : z=x := le_antisymm (he ▸ hz.2) hz.1
    subst z
    subst y
    simpa using (sub_le_sub_right hL (highPoly I w n x)).trans (le_max_left _ (U-highPoly I w n x))
  · let a := (y-z)/(y-x)
    let b := (z-x)/(y-x)
    have hd : 0<y-x := sub_pos.2 hp
    have ha : 0≤a := div_nonneg (sub_nonneg.2 hz.2) hd.le
    have hb : 0≤b := div_nonneg (sub_nonneg.2 hz.1) hd.le
    have hab : a+b=1 := by dsimp [a,b]; field_simp [hd.ne']; ring
    have he : a*x+b*y=z := by dsimp [a,b]; field_simp [hd.ne']; ring
    have H := hG.2 (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) ha hb hab
    simp only [smul_eq_mul,he] at H
    have hP := highPoly_chord I w n hx hxy ha hb hab
    rw [he] at hP
    have hLa := mul_le_mul_of_nonneg_left hL ha
    have hUb := mul_le_mul_of_nonneg_left hU hb
    let B := max (L-highPoly I w n x) (U-highPoly I w n y)
    have hBL := mul_le_mul_of_nonneg_left (le_max_left (L-highPoly I w n x) (U-highPoly I w n y)) ha
    have hBU := mul_le_mul_of_nonneg_left (le_max_right (L-highPoly I w n x) (U-highPoly I w n y)) hb
    have hBW : a*B+b*B=B := by rw [← add_mul,hab,one_mul]
    have hK : 0≤highCurvature I w n y := by
      have hy := hx.trans hxy
      exact Finset.sum_nonneg fun _ _ => by positivity
    have habq : a*b≤(1:ℝ)/4 := by nlinarith only [sq_nonneg (a-b),sq_nonneg (a+b),congrArg (·^2) hab]
    have hE := mul_le_mul_of_nonneg_right habq (show 0≤(y-x)^2/2*highCurvature I w n y by positivity)
    change G z-highPoly I w n z≤B+_
    change a*(L-highPoly I w n x)≤a*B at hBL
    change b*(U-highPoly I w n y)≤b*B at hBU
    linarith only [H,hP,hLa,hUb,hBL,hBU,hBW,hE]

end Response.SATSign