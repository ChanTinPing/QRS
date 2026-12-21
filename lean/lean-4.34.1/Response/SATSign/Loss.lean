module

public import Response.SATSign.Faces
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace Response.SATSign

noncomputable def loss (b n w : ℝ) : ℝ :=
  let m := Real.sqrt (n^2+w)
  ((2/3-b)*m+(1/3-b)*n)*(m-n)^2

private noncomputable def lossSlope (b n w : ℝ) : ℝ :=
  let m := Real.sqrt (n^2+w)
  (2-3*b)*m/2-(1-b)*n + b*n^2/(2*m)

private theorem deriv_sqrt_shift {n w : ℝ} (hw : 0 < n^2+w) :
    HasDerivAt (fun x => Real.sqrt (n^2+x)) (1/(2*Real.sqrt (n^2+w))) w := by
  convert (Real.hasDerivAt_sqrt hw.ne').comp w ((hasDerivAt_id w).const_add (n^2)) using 1
  · rfl
  · simp

theorem loss_deriv {b n w : ℝ} (hw : 0 < n^2+w) :
    HasDerivAt (loss b n) (lossSlope b n w) w := by
  let m := Real.sqrt (n^2+w)
  have hm : 0 < m := Real.sqrt_pos.2 hw
  have h := deriv_sqrt_shift hw
  have h1 := (HasDerivAt.const_mul (2/3-b) h).add_const ((1/3-b)*n)
  have h2 := (h.sub_const n).pow 2
  have h3 := h1.mul h2
  convert h3 using 1
  · rfl
  · norm_num only [Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one, lossSlope]
    change (2-3*b)*m/2-(1-b)*n+b*n^2/(2*m) =
      (2/3-b)*(1/(2*m))*(m-n)^2+((2/3-b)*m+(1/3-b)*n)*(2*(m-n)*(1/(2*m)))
    field_simp [hm.ne']
    ring

theorem loss_deriv_formula {b n w : ℝ} (hw : 0<n^2+w) :
    deriv (loss b n) w = (2-3*b)*Real.sqrt (n^2+w)/2-(1-b)*n +
      b*n^2/(2*Real.sqrt (n^2+w)) := (loss_deriv hw).deriv

theorem loss_deriv2 {b n w : ℝ} (hw : 0 < n^2+w) :
    HasDerivAt (deriv (loss b n))
      ((2-3*b-b*(n/(Real.sqrt (n^2+w)))^2)/(4*Real.sqrt (n^2+w))) w := by
  let m := Real.sqrt (n^2+w)
  have hm : 0 < m := Real.sqrt_pos.2 hw
  have h := deriv_sqrt_shift hw
  have ha := (HasDerivAt.const_mul (2-3*b) h).div_const 2
  have hb := HasDerivAt.const_mul (b*n^2) (HasDerivAt.const_mul (2:ℝ) h |>.inv (by positivity))
  have hc := (ha.sub_const ((1-b)*n)).add hb
  have changeDeriv : deriv (loss b n) =ᶠ[nhds w] lossSlope b n := by
    have hn : ∀ᶠ x in nhds w, 0 < n^2+x :=
      (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds hw)
    filter_upwards [hn] with x hx
    exact (loss_deriv hx).deriv
  apply changeDeriv.hasDerivAt_iff.mpr
  convert hc using 1
  · ext x
    unfold lossSlope
    simp [div_eq_mul_inv]
  · change (2-3*b-b*(n/m)^2)/(4*m) = _
    field_simp [show Real.sqrt (n^2+w) ≠ 0 by exact hm.ne', hm.ne']
    ring

/-- A common quadratic term controls face interpolation even when all
other coordinates enter its linear and constant terms. -/
theorem quad_loss_semiconvex {a z b n A B D C : ℝ} (ha : 0 ≤ a) (hn : 0 < n)
    (hb : ∀ x ∈ Set.Icc a z,
      (2-3*b-b*(n/Real.sqrt (n^2+x))^2)/(8*Real.sqrt (n^2+x)) ≤ 2*A+C) :
    ConvexOn ℝ (Set.Icc a z)
      (fun x => A*x^2+B*x+D-loss b n x/2+C*x^2/2) := by
  let f := fun x => A*x^2+B*x+D-loss b n x/2+C*x^2/2
  let f' := fun x => 2*A*x+B-deriv (loss b n) x/2+C*x
  have hc : Continuous f := by unfold f loss; fun_prop
  have hdom {x : ℝ} (hx : x ∈ Set.Icc a z) : 0 < n^2+x :=
    add_pos_of_pos_of_nonneg (by positivity) (ha.trans hx.1)
  have hfd {x : ℝ} (hx : 0 < n^2+x) : HasDerivAt f (f' x) x := by
    have hh := hasDerivAt_id x
    have hg := (((HasDerivAt.const_mul A (hh.pow 2)).add (HasDerivAt.const_mul B hh)).add_const D).sub
      ((loss_deriv (b := b) hx).div_const 2) |>.add ((HasDerivAt.const_mul C (hh.pow 2)).div_const 2)
    convert hg using 1
    · rfl
    · dsimp [f']
      rw [(loss_deriv (b := b) hx).deriv]
      ring
  have hdd {x : ℝ} (hx : 0 < n^2+x) :
      HasDerivAt (deriv f)
      (2*A+C-(2-3*b-b*(n/Real.sqrt (n^2+x))^2)/(8*Real.sqrt (n^2+x))) x := by
    have he : deriv f =ᶠ[nhds x] f' := by
      have hp : ∀ᶠ y in nhds x, 0 < n^2+y :=
        (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds hx)
      filter_upwards [hp] with y hy
      exact (hfd hy).deriv
    apply he.hasDerivAt_iff.mpr
    have h1 := (HasDerivAt.const_mul (2*A) (hasDerivAt_id x)).add_const B
    have h2 := (loss_deriv2 (b:=b) hx).div_const 2
    have h3 := HasDerivAt.const_mul C (hasDerivAt_id x)
    convert (h1.sub h2).add h3 using 1
    · rfl
    · ring
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _) hc.continuousOn
  · intro x hx
    exact (hfd (hdom (interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    exact (hdd (hdom (interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv f) x
    rw [(hdd (hdom (interior_subset hx))).deriv]
    exact sub_nonneg.mpr (hb x (interior_subset hx))


/-- The two rational curvature envelopes in the fixed-face reduction. -/
theorem low_face_curvature {b n m A : ℝ} (hb : 0.375 ≤ b) (hn : 0.267 ≤ n)
    (hm : 0.370 ≤ m) (hm' : m ≤ 0.384) (hA : 0.09 ≤ 2*A) :
    (2-3*b-b*(n/m)^2)/(8*m) ≤ 2*A+0.15 := by
  have hm0 : 0 < m := by linarith
  have hnm : (0.267:ℝ)/0.384 ≤ n/m := by
    apply (le_div_iff₀ hm0).2
    linarith
  have hq : (0.267/0.384 : ℝ)^2 ≤ (n/m)^2 := by
    exact pow_le_pow_left₀ (by norm_num) hnm _
  have hb0 : 0 ≤ b := by linarith
  have hq1 := mul_le_mul_of_nonneg_left hq hb0
  have hq2 := mul_le_mul_of_nonneg_right hb (show 0 ≤ (0.267/0.384 : ℝ)^2 by positivity)
  have hnum : 2-3*b-b*(n/m)^2 ≤ 0.875-0.375*(0.267/0.384 : ℝ)^2 := by linarith
  calc
    _ ≤ (0.875-0.375*(0.267/0.384 : ℝ)^2)/(8*m) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (0.875-0.375*(0.267/0.384 : ℝ)^2)/(8*0.370) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    _ ≤ _ := by norm_num; linarith

theorem bridge_face_curvature {b n m A : ℝ} (hb : 0.36 ≤ b) (hm : 0.38 ≤ m)
    (hA : 0 ≤ 2*A) : (2-3*b-b*(n/m)^2)/(8*m) ≤ 2*A+0.31 := by
  have hm0 : 0 < m := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hprod := mul_nonneg hb0 (sq_nonneg (n/m))
  have hnum : 2-3*b-b*(n/m)^2 ≤ 0.92 := by linarith
  calc
    _ ≤ 0.92/(8*m) := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ 0.92/(8*0.38) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    _ ≤ _ := by norm_num; linarith

theorem low_face_allowance {w η : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 0.0084) (hη : 0.83 ≤ η) :
    0.15*w^2/2 < 0.0000081*η := by
  have h₀ := pow_le_pow_left₀ hw hw' 2
  nlinarith

theorem bridge_face_allowance {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 0.0079) :
    0.31*w^2/2 < 0.000019 := by
  have h₀ := pow_le_pow_left₀ hw hw' 2
  nlinarith


noncomputable def lossPrice (b n m : ℝ) : ℝ :=
  ((2/3-b)*m+(1/3-b)*n)/(m+n)^2

/-- This price is a concave quadratic in the reciprocal coordinate.
Its minimum on any positive interval is at an endpoint, with no
assumption on b and no differentiation of the square root. -/
theorem lossPrice_endpoint_min {b n a m z : ℝ} (hn : 0 ≤ n)
    (ha : 0 < a+n) (ham : a ≤ m) (hmz : m ≤ z) :
    min (lossPrice b n a) (lossPrice b n z) ≤ lossPrice b n m := by
  let f := fun s : ℝ => n/3*s^2-(2/3-b)*s
  let l := (z+n)⁻¹
  let u := (a+n)⁻¹
  let s := (m+n)⁻¹
  have hm : 0 < m+n := by linarith
  have hz : 0 < z+n := by linarith
  have hs : s ∈ Set.Icc l u := by
    constructor
    · simpa only [s,l,one_div] using one_div_le_one_div_of_le hm (show m+n ≤ z+n by linarith)
    · simpa only [s,u,one_div] using one_div_le_one_div_of_le ha (show a+n ≤ m+n by linarith)
  have hcv : ConvexOn ℝ (Set.Icc l u) (fun x => f x+0*x^2/2) := by
    have hsub : Set.Icc l u ⊆ Set.Ici 0 := fun _ hx =>
      (inv_nonneg.mpr hz.le).trans hx.1
    have hsq := ((convexOn_pow (𝕜:=ℝ) 2).subset hsub (convex_Icc _ _)).smul (show 0 ≤ n/3 by positivity)
    have hlin : ConvexOn ℝ (Set.Icc l u) (fun x => -(2/3-b)*x) := by
      refine ⟨convex_Icc _ _,?_⟩
      intro x hx y hy p q hp hq hpq
      simp only [smul_eq_mul]
      ring_nf
      exact le_rfl
    have h := hsq.add hlin
    convert h using 1
    ext x
    simp [f,smul_eq_mul,sub_eq_add_neg,Pi.add_apply]
    ring
  have fprice (x : ℝ) (hx : 0 < x+n) : f (x+n)⁻¹ = -lossPrice b n x := by
    unfold f lossPrice
    field_simp [hx.ne']
    ring
  have hbd := face_interval hs (c := 0) (by norm_num) hcv
    (b := max (f l) (f u)) (by simp)
  dsimp [s,l,u] at hbd
  rw [fprice m hm, fprice z hz, fprice a ha] at hbd
  rcases le_total (lossPrice b n a) (lossPrice b n z) with h|h
  · rw [min_eq_left h]
    rw [max_eq_right (neg_le_neg h)] at hbd
    linarith
  · rw [min_eq_right h]
    rw [max_eq_left (neg_le_neg h)] at hbd
    linarith

end Response.SATSign


