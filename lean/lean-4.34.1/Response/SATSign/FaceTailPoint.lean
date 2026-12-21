module

public import Response.SATSign.FaceQuantize
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

namespace Response.SATSign
open Set

noncomputable def tailRatio (v z : ℝ) : ℝ := (1-z)/(1-v*z)

theorem tailDen_pos {v z : ℝ} (hv : 0≤v) (hv' : v<1) (hz : z∈Icc (0:ℝ) 1) :
    0<1-v*z := sub_pos.mpr ((mul_le_of_le_one_right hv hz.2).trans_lt hv')

theorem tailRatio_unit {v z : ℝ} (hv : 0≤v) (hv' : v<1) (hz : z∈Icc (0:ℝ) 1) :
    tailRatio v z∈Icc (0:ℝ) 1 := by
  have h := tailDen_pos hv hv' hz
  exact ⟨div_nonneg (sub_nonneg.2 hz.2) h.le,
    (div_le_one h).2 (sub_le_sub_left (mul_le_of_le_one_left hz.1 hv'.le) _)⟩

noncomputable def tailPerspective (s : ℕ) (v z : ℝ) : ℝ :=
  (1-v*z)*(tailRatio v z)^s

theorem tailPerspective_convex (s : ℕ) {v : ℝ} (hv : 0≤v) (hv' : v<1) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (tailPerspective s v) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  let m := a*x+b*y
  let dx := 1-v*x
  let dy := 1-v*y
  let dm := 1-v*m
  let A := a*dx/dm
  let B := b*dy/dm
  have hdx : 0<dx := tailDen_pos hv hv' hx
  have hdy : 0<dy := tailDen_pos hv hv' hy
  have hm : m∈Icc (0:ℝ) 1 := by
    have haf := convex_Icc (0:ℝ) 1 hx hy ha hb hab
    simpa [m,smul_eq_mul] using haf
  have hdm : 0<dm := tailDen_pos hv hv' hm
  have hA : 0≤A := by unfold A; positivity
  have hB : 0≤B := by unfold B; positivity
  have hDe : a*dx+b*dy=dm := by
    unfold dx dy dm m
    linear_combination hab
  have hAB : A+B=1 := by unfold A B; rw [← add_div,hDe,div_self hdm.ne']
  have hx' : tailRatio v x∈Ici (0:ℝ) := (tailRatio_unit hv hv' hx).1
  have hy' : tailRatio v y∈Ici (0:ℝ) := (tailRatio_unit hv hv' hy).1
  have hc : tailRatio v m=A*tailRatio v x+B*tailRatio v y := by
    unfold tailRatio A B
    have he : a*(1-x)+b*(1-y)=1-m := by unfold m; linear_combination hab
    change (1-m)/dm=(a*dx/dm)*((1-x)/dx)+(b*dy/dm)*((1-y)/dy)
    have h₁ : (a*dx/dm)*((1-x)/dx)=a*(1-x)/dm := by field_simp [hdx.ne',hdm.ne']
    have h₂ : (b*dy/dm)*((1-y)/dy)=b*(1-y)/dm := by field_simp [hdy.ne',hdm.ne']
    rw [h₁,h₂,← add_div,he]
  have H := (convexOn_pow (𝕜:=ℝ) s).2 hx' hy' hA hB hAB
  simp only [smul_eq_mul] at H
  rw [← hc] at H
  have h := mul_le_mul_of_nonneg_left H hdm.le
  change dm*(tailRatio v m)^s≤a*(dx*(tailRatio v x)^s)+b*(dy*(tailRatio v y)^s)
  have hAe : dm*A=a*dx := by unfold A; field_simp [hdm.ne']
  have hBe : dm*B=b*dy := by unfold B; field_simp [hdm.ne']
  rw [mul_add,← mul_assoc,← mul_assoc,hAe,hBe] at h
  simpa only [mul_assoc] using h

theorem tailPerspective_continuous (s : ℕ) {v : ℝ} (hv : 0≤v) (hv' : v<1) :
    ContinuousOn (tailPerspective s v) (Icc (0:ℝ) 1) := by
  have H : ContinuousOn (tailRatio v) (Icc (0:ℝ) 1) := by
    unfold tailRatio
    exact (continuous_const.sub continuous_id).continuousOn.div
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      (fun _ hz=>(tailDen_pos hv hv' hz).ne')
  unfold tailPerspective
  exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.mul (H.pow s)

theorem tailPerspective_succ (s : ℕ) {v z : ℝ} (hv : 0≤v) (hv' : v<1)
    (hz : z∈Icc (0:ℝ) 1) :
    tailPerspective (s+1) v z=(1-z)*(tailRatio v z)^s := by
  have h := tailDen_pos hv hv' hz
  unfold tailPerspective
  rw [pow_succ]
  nth_rw 2 [tailRatio]
  field_simp
  <;> ring

theorem tailPerspective_range (s : ℕ) {v z : ℝ} (hv : 0≤v) (hv' : v<1)
    (hz : z∈Icc (0:ℝ) 1) :
    0≤tailPerspective (s+1) v z ∧ tailPerspective (s+1) v z≤1-z := by
  rw [tailPerspective_succ s hv hv' hz]
  exact ⟨mul_nonneg (sub_nonneg.2 hz.2) (pow_nonneg (tailRatio_unit hv hv' hz).1 _),
    mul_le_of_le_one_right (sub_nonneg.2 hz.2)
      (pow_le_one₀ (tailRatio_unit hv hv' hz).1 (tailRatio_unit hv hv' hz).2)⟩

theorem one_sub_pow_le_nat (x : ℝ) (n : ℕ) (hx : 0≤x) (hx' : x≤1) :
    1-x^n≤(n:ℝ)*(1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ,show 1-x^n*x=(1-x^n)+x^n*(1-x) by ring,add_mul,one_mul]
    exact add_le_add ih (mul_le_of_le_one_left (sub_nonneg.2 hx') (pow_le_one₀ hx hx'))

/-- The maximum of u exp(-(t+1)u) follows from a tangent to exp,
not differentiation or a nonconstructive optimizer. -/
theorem tailPower_price (x : ℝ) (t : ℕ) (hx : 0≤x) (hx' : x≤1) :
    x^(t+1)*(1-x)≤1/((2718/1000:ℝ)*((t:ℝ)+1)) := by
  let T : ℝ := (t:ℝ)+1
  have hT : 0<T := by unfold T; positivity
  have hX : 0≤1-x := sub_nonneg.2 hx'
  have hP : x≤Real.exp (x-1) := by linarith only [Real.add_one_le_exp (x-1)]
  have hp := pow_le_pow_left₀ hx hP (t+1)
  rw [← Real.exp_natCast_mul] at hp
  have hE : Real.exp (((t+1:ℕ):ℝ)*(x-1))=Real.exp (-(T*(1-x))) := by
    push_cast
    congr 1
    unfold T
    ring
  rw [hE] at hp
  have h := Real.add_one_le_exp (T*(1-x)-1)
  have hh : T*(1-x)≤Real.exp (T*(1-x)-1) := by linarith only [h]
  have ht := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(T*(1-x)))).le
  rw [← Real.exp_add,show T*(1-x)-1+ -(T*(1-x))=(-1:ℝ) by ring] at ht
  have ht' : (T*(1-x))*Real.exp (-(T*(1-x)))≤(Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg]
    exact ht
  have hE1 : (2718/1000:ℝ)≤Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hInv : (Real.exp 1)⁻¹≤(2718/1000:ℝ)⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).2 hE1
  apply (le_div_iff₀ (show 0<(2718/1000:ℝ)*T by positivity)).2
  have H := mul_le_mul_of_nonneg_right hp hX
  have H' := mul_le_mul_of_nonneg_right H (show 0≤(2718/1000:ℝ)*T by positivity)
  have hxInv := mul_le_mul_of_nonneg_left (ht'.trans hInv) (show (0:ℝ)≤2718/1000 by norm_num)
  norm_num at hxInv
  nlinarith only [H',hxInv]

end Response.SATSign
