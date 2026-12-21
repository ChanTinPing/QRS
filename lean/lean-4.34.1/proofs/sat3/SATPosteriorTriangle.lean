module

public import SATSelectedPosteriorPair
@[expose] public section

/-! Quadratic majorants for power sums on the joint posterior support. -/

noncomputable section
namespace Response.SATSign
open Finset MeasureTheory
open Response.ER (UnitInterval Law)
open Response.SAT

private theorem symmetric_power_chord (k : ℕ) {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hdm : d ≤ m) :
    m^2*((d+m)^k+(-d+m)^k-2*m^k) ≤ d^2*((m+m)^k+(-m+m)^k-2*m^k) := by
  let F (a : ℝ) (j : ℕ) := (a^j+(-a)^j)*m^(k-j)*(k.choose j : ℝ)
  have he (a : ℝ) : (a+m)^k+(-a+m)^k = ∑ j ∈ range (k+1), F a j := by
    rw [add_pow a m, add_pow (-a) m, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [F, add_mul]
  have hzero (a : ℝ) : F a 0 = 2*m^k := by
    simp only [F, pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    norm_num
  rw [he d, he m, sum_range_succ' (f:=F d), sum_range_succ' (f:=F m)]
  simp only [hzero, add_sub_cancel_right, mul_sum]
  apply sum_le_sum
  intro j _
  rcases Nat.even_or_odd (j+1) with hj | hj
  · have hj₂ : j+1 = (j-1)+2 := by
      cases j with
      | zero => norm_num at hj
      | succ j => omega
    have hpow : m^2*d^(j+1) ≤ d^2*m^(j+1) := by
      rw [hj₂, pow_add d, pow_add m]
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hdm (j-1))
        (mul_nonneg (sq_nonneg m) (sq_nonneg d))
      convert h using 1 <;> ring
    have hf := mul_le_mul_of_nonneg_right hpow
      (show 0 ≤ 2*m^(k-(j+1))*(k.choose (j+1) : ℝ) by positivity)
    simp only [F, hj.neg_pow]
    convert hf using 1 <;> ring
  · simp only [F, hj.neg_pow, add_neg_cancel, zero_mul, mul_zero, le_refl]

private def posteriorRemainder {K : Type*} [Semiring K] (n : ℕ) (r x : K) : K :=
  ∑ j ∈ range (n+1), (j+1 : K)*r^j*x^(n-j)

private theorem posteriorRemainder_mono (n : ℕ) {r x y : ℝ} (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hxy : x ≤ y) : posteriorRemainder n r x ≤ posteriorRemainder n r y :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _)
    (mul_nonneg (by positivity) (pow_nonneg hr _))

private theorem posteriorRemainder_succ (n : ℕ) (r x : ℝ) :
    posteriorRemainder (n+1) r x = x*posteriorRemainder n r x+((n:ℝ)+2)*r^(n+1) := by
  unfold posteriorRemainder
  rw [sum_range_succ, mul_sum]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
  rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [show n+1-j=(n-j)+1 by have := mem_range.mp hj; omega, pow_succ]
  ring

private theorem posteriorTaylor (n : ℕ) (r x : ℝ) :
    x^(n+2) = r^(n+2)+((n:ℝ)+2)*r^(n+1)*(x-r)+(x-r)^2*posteriorRemainder n r x := by
  induction n with
  | zero => simp [posteriorRemainder]; ring
  | succ n ih =>
    rw [show n+1+2=(n+2)+1 by omega, pow_succ x, pow_succ r, posteriorRemainder_succ]
    rw [show n+1+1=(n+1)+1 by rfl, pow_succ r (n+1)]
    push_cast
    rw [ih]
    ring

theorem posteriorPower_tangent (j : ℕ) {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    r^(j+1)+((j:ℝ)+1)*r^j*(x-r) ≤ x^(j+1) := by
  cases j with
  | zero => norm_num
  | succ j =>
    have hD : 0 ≤ posteriorRemainder j r x := by
      unfold posteriorRemainder
      exact sum_nonneg fun i _=>mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hr _)) (pow_nonneg hx _)
    have h := le_add_of_nonneg_right (a:=r^(j+2)+((j:ℝ)+2)*r^(j+1)*(x-r))
      (mul_nonneg (sq_nonneg (x-r)) hD)
    rw [← posteriorTaylor] at h
    push_cast
    convert h using 1
    ring

/-- A balanced coefficient makes the quadratic tangent exact at the two
opposite corners of the sum-restricted unit square. -/
def posteriorMajorantCurvature {K : Type*} [Field K] (n : ℕ) (r : K) : K :=
  (r^2*posteriorRemainder n r 0+(1-r)^2*posteriorRemainder n r 1)/(r^2+(1-r)^2)

def posteriorMajorant (n : ℕ) (r x : ℝ) : ℝ :=
  r^(n+2)+((n:ℝ)+2)*r^(n+1)*(x-r)+posteriorMajorantCurvature n r*(x-r)^2

theorem ratCast_posteriorMajorantCurvature (n : ℕ) (r : ℚ) :
    ((posteriorMajorantCurvature n r : ℚ) : ℝ) = posteriorMajorantCurvature n (r : ℝ) := by
  unfold posteriorMajorantCurvature posteriorRemainder
  push_cast
  rfl

/-- Every power sum on the triangle is majorized by the corresponding
quadratic sums. The same bound works for every posterior supported there. -/
theorem posteriorMajorant_triangle (n : ℕ) {r u v : ℝ} (hr : 0 ≤ r) (hr₂ : r ≤ 1/2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v ≤ 1) :
    u^(n+2)+v^(n+2) ≤ posteriorMajorant n r u+posteriorMajorant n r v := by
  wlog huv : v ≤ u
  · rw [add_comm (u^(n+2)) (v^(n+2)), add_comm (posteriorMajorant n r u) (posteriorMajorant n r v)]
    exact this n hr hr₂ hv hu (by linarith only [hs]) (le_of_not_ge huv)
  let D := posteriorRemainder n r
  let C := posteriorMajorantCurvature n r
  let H := posteriorMajorant n r
  have he (x : ℝ) : H x-x^(n+2) = (x-r)^2*(C-D x) := by
    unfold H posteriorMajorant C D
    rw [posteriorTaylor n r x]
    ring
  have hr' : 0 < 1-r := by linarith only [hr₂]
  have hden : 0 < r^2+(1-r)^2 := add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_pos hr')
  have hbal : r^2*(C-D 0)+(1-r)^2*(C-D 1) = 0 := by
    unfold C posteriorMajorantCurvature D
    field_simp [hden.ne']
    ring
  have hmid : D (1/2) ≤ C := by
    have hb : D (1/2) ≤ (D 0+D 1)/2 := by
      unfold D posteriorRemainder
      rw [← sum_add_distrib]
      simp only [div_eq_mul_inv, sum_mul, one_mul]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_add]
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
      have h := (convexOn_pow (n-j)).2 (x:=(0:ℝ)) (y:=1) (by simp) (by simp)
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
        (by norm_num : (1/2:ℝ)+1/2=1)
      convert h using 1
      · norm_num [smul_eq_mul]
      · norm_num [smul_eq_mul]
        ring
    refine hb.trans ?_
    have hl := posteriorRemainder_mono n hr (show (0:ℝ) ≤ 0 by rfl) (by norm_num : (0:ℝ) ≤ 1)
    have hsq := pow_le_pow_left₀ hr (show r ≤ 1-r by linarith only [hr₂]) 2
    unfold C posteriorMajorantCurvature
    apply (le_div_iff₀ hden).mpr
    change (D 0+D 1)/2*(r^2+(1-r)^2) ≤ r^2*D 0+(1-r)^2*D 1
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr hl)]
  have hsmall (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) : x^(n+2) ≤ H x := by
    rw [← sub_nonneg, he]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((posteriorRemainder_mono n hr hx hx').trans hmid))
  have hend (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) : s^(n+2) ≤ H s+H 0 := by
    have hz := hsmall 0 (by norm_num) (by norm_num)
    rw [zero_pow (show n+2 ≠ 0 by omega)] at hz
    by_cases h : s ≤ 1/2
    · exact (hsmall s hs₀ h).trans (le_add_of_nonneg_right hz)
    by_cases hD : D s ≤ C
    · have hp := mul_nonneg (sq_nonneg (s-r)) (sub_nonneg.mpr hD)
      linarith only [hp, he s, hz]
    have hs' : r ≤ s := hr₂.trans (lt_of_not_ge h).le
    have hm := posteriorRemainder_mono n hr hs₀ hs₁
    have hp := mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hs') (sub_le_sub_right hs₁ r) 2)
      (sub_le_sub_right hm C) (sub_nonneg.mpr (le_of_not_ge hD)) (sq_nonneg (1-r))
    have hzero := he 0
    rw [zero_pow (show n+2 ≠ 0 by omega), sub_zero, zero_sub, neg_sq] at hzero
    linarith only [hp, he s, hzero, hbal]
  let m := (u+v)/2
  let d := (u-v)/2
  have hm : 0 ≤ m := div_nonneg (add_nonneg hu hv) (by norm_num)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr huv) (by norm_num)
  have hdm : d ≤ m := by unfold d m; linarith only [hv]
  rcases hm.eq_or_lt with h | h
  · have hu₀ : u = 0 := by unfold m at h; linarith only [h, hu, hv]
    have hv₀ : v = 0 := by unfold m at h; linarith only [h, hu, hv]
    simpa only [hu₀, hv₀, H] using add_le_add (hsmall 0 (by norm_num) (by norm_num))
      (hsmall 0 (by norm_num) (by norm_num))
  have hp := symmetric_power_chord (n+2) hm hd hdm
  rw [show -m+m=0 by ring, show (0:ℝ)^(n+2)=0 by simp [zero_pow], add_zero,
    show d+m=u by unfold d m; ring, show -d+m=v by unfold d m; ring,
    show m+m=u+v by unfold m; ring] at hp
  have hE := mul_le_mul_of_nonneg_left (hend (u+v) (add_nonneg hu hv) hs) (sq_nonneg d)
  have hm' : m ≤ 1/2 := by unfold m; linarith only [hs]
  have hI := mul_le_mul_of_nonneg_left (hsmall m hm hm')
    (show 0 ≤ 2*(m^2-d^2) by nlinarith only [pow_le_pow_left₀ hd hdm 2])
  have hH : m^2*(H u+H v) = 2*(m^2-d^2)*H m+d^2*(H (u+v)+H 0) := by
    unfold H posteriorMajorant m d
    ring
  change u^(n+2)+v^(n+2) ≤ H u+H v
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
  linarith only [hp, hE, hI, hH]

/-- Integrate the triangle majorant against the two actual orientations
of the same stationary posterior. The resulting bound uses only its first
and second moments. -/
theorem stationaryPosteriorMoment_majorant {ρ : Law} {ν : ChannelLaw} {d r : ℝ}
    (hcal : Calibrated ρ ν) (hreg : Regular ρ) (hfix : ν = transform d ν)
    (hr : 0 ≤ r) (hr₂ : r ≤ 1/2) (n : ℕ) :
    mixed ν (n+2) 0 ≤ r^(n+2)+((n:ℝ)+2)*r^(n+1)*(lawMoment ρ 1-r)+
      posteriorMajorantCurvature n r*(mixed ν 2 0-2*r*lawMoment ρ 1+r^2) := by
  let Δ := posteriorPairLaw d ν
  let H := posteriorMajorant n r
  let C := posteriorMajorantCurvature n r
  let A := r^(n+2)-((n:ℝ)+2)*r^(n+1)*r+C*r^2
  let B := ((n:ℝ)+2)*r^(n+1)-2*C*r
  have he (x : ℝ) : H x = A+B*x+C*x^2 := by unfold H posteriorMajorant A B; ring
  let _ : IsProbabilityMeasure Δ := posteriorPairLaw_probability hcal hreg
  have hh (f : UnitInterval × UnitInterval → ℝ) (hf : Continuous f)
      (hm₁ : (∫ p, f p ∂Δ) = lawMoment ρ 1) (hm₂ : (∫ p, (f p)^2 ∂Δ) = mixed ν 2 0) :
      Integrable (fun p => H (f p)) Δ ∧
        (∫ p, H (f p) ∂Δ) = A+B*lawMoment ρ 1+C*mixed ν 2 0 := by
    have h₁ := (compact_int (P:=Δ) hf).const_mul B
    have h₂ : Integrable (fun p => C*(f p)^2) Δ := (compact_int (P:=Δ) (hf.pow 2)).const_mul C
    have h₀ : Integrable (fun _ : UnitInterval × UnitInterval => A) Δ := integrable_const _
    constructor
    · have hH : (fun p => H (f p)) = fun p => A+B*f p+C*(f p)^2 := funext fun p => he (f p)
      rw [hH]
      exact (h₀.add h₁).add h₂
    · simp only [he]
      have hsum := integral_add (h₀.add h₁) h₂
      simp only [Pi.add_apply] at hsum
      rw [hsum, integral_add h₀ h₁, integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_const_mul, hm₁, hm₂]
  have hM₁ := posteriorPairLaw_moments hcal hreg hfix 1
  have hμ : mixed ν 1 0 = lawMoment ρ 1 := Shape.mean hcal 0
  simp only [pow_one, hμ] at hM₁
  have hM₂ := posteriorPairLaw_moments hcal hreg hfix 2
  have hMk := posteriorPairLaw_moments hcal hreg hfix (n+2)
  have hF := hh (fun p => p.1.val) (by fun_prop) hM₁.1 hM₂.1
  have hG := hh (fun p => p.2.val) (by fun_prop) hM₁.2 hM₂.2
  have hU : Integrable (fun p : UnitInterval × UnitInterval => p.1.val^(n+2)) Δ := compact_int (by fun_prop)
  have hV : Integrable (fun p : UnitInterval × UnitInterval => p.2.val^(n+2)) Δ := compact_int (by fun_prop)
  have h := integral_mono_ae (hU.add hV) (hF.1.add hG.1) (by
    filter_upwards [posteriorPairLaw_triangle d ν] with p hp
    exact posteriorMajorant_triangle n hr hr₂ p.1.property.1 p.2.property.1 hp)
  simp only [Pi.add_apply] at h
  rw [integral_add hU hV, integral_add hF.1 hG.1, hMk.1, hMk.2, hF.2, hG.2] at h
  unfold A B C at h
  linarith only [h]

end Response.SATSign
