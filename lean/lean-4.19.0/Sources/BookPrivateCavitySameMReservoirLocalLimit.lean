module

public import BookPrivateCavitySameMReservoirGaussianPhysical
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators Topology Interval
open Filter Set MeasureTheory

theorem gaussMain_integral :
    (∫ x : ℝ,gaussMain x)=((Real.sqrt (2*Real.pi):ℝ):ℂ) := by
  have hi := integrable_exp_neg_mul_sq (b:=(1/2:ℝ)) (by norm_num)
  have h := Complex.ofRealCLM.integral_comp_comm hi
  have h₁ := integral_gaussian (1/2)
  have he (x : ℝ) : -(1/2:ℝ)*x^2=-x^2/2 := by ring
  simp_rw [he,Complex.ofRealCLM_apply] at h
  rw [show gaussMain = fun x => (Real.exp (-x^2/2):ℂ) from rfl,h]
  simp_rw [he] at h₁
  rw [h₁]
  congr 2
  ring

theorem ordinary_reservoir_local_limit
    {E K : ℕ→Type*} [∀ n,DecidableEq (E n)] [∀ n,DecidableEq (K n)]
    (L : ∀ n,Finset (E n)) (A : ∀ n,Finset (K n)) (C : ∀ n,K n→Finset (E n))
    (Δ t : ℕ→ℕ) (a : ℕ→ℝ)
    (ha : ∀ n,0<a n) (hL : ∀ n,0<(L n).card)
    (hA : ∀ n, Admissible (Δ n) (L n) (A n) (C n))
    (hF : ∀ n v,v∈L n → Compatible (A n) (C n) {v})
    (hsmall : ∀ n, Real.exp 1*a n*(1+(Δ n:ℝ))≤1/16)
    (hprec : ∀ n,(Real.exp 1)^2*a n*(Δ n:ℝ)≤1/128)
    (hmean : ∀ n,ordinaryMean (L n) (A n) (C n) (a n)=(t n:ℝ))
    (hMass : Tendsto (fun n => ((L n).card:ℝ)*a n) atTop atTop)
    (δ : ℝ) (hδ : 0<δ) (hδπ : δ≤Real.pi) (hδC : 128*Real.exp 1*δ≤1/4)
    (hFar : ∀ n,a n*(1+(Δ n:ℝ))≤(1-Real.cos δ)/512) :
    Tendsto (fun n =>
      (Real.sqrt (ordinaryVariance (L n) (A n) (C n) (a n)):ℂ) *
      (exactSizeSigned (L n) (A n) (C n) ∅ (a n) (t n) /
        logActivityPartition (L n) (A n) (C n) (a n:ℂ) 0)) atTop
    (𝓝 ((Real.sqrt (2*Real.pi)/(2*Real.pi):ℝ):ℂ)) := by
  let V (n : ℕ) := ordinaryVariance (L n) (A n) (C n) (a n)
  let b (n : ℕ) := Real.sqrt (V n)
  let Z (n : ℕ) := logActivityPartition (L n) (A n) (C n) (a n:ℂ)
  let F (n : ℕ) := centeredCharacteristic (Z n) (t n:ℝ)
  let K₀ := 128*Real.exp 1
  let c := (1-Real.cos δ)/32
  have hc : 0<c := by
    have hl := Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩
      ⟨hδ.le,hδπ⟩ hδ
    rw [Real.cos_zero] at hl
    dsimp [c]
    linarith
  have hScale (n : ℕ) :
      ((L n).card:ℝ)*a n/4≤V n ∧ V n≤2*((L n).card:ℝ)*a n :=
    ordinaryVariance_scale (Δ n) (L n) (A n) (C n) (a n) (ha n).le
      (hA n) (hsmall n) (hprec n) (hF n)
  have hVp (n : ℕ) : 0<V n := by
    have hp : 0<((L n).card:ℝ)*a n/4 :=
      div_pos (mul_pos (by exact_mod_cast hL n) (ha n)) (by norm_num)
    exact hp.trans_le (hScale n).1
  have hb (n : ℕ) : 0<b n := Real.sqrt_pos_of_pos (hVp n)
  have hbV (n : ℕ) : (b n)^2=V n := Real.sq_sqrt (hVp n).le
  have hVinf : Tendsto V atTop atTop := tendsto_atTop_mono (fun n => (hScale n).1)
    (by convert hMass.const_mul_atTop (show (0:ℝ)<1/4 by norm_num) using 1; funext n; ring)
  have hbInf : Tendsto b atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [hVinf.eventually_ge_atTop ((max 0 B)^2)] with n h
    exact (le_max_right 0 B).trans ((Real.le_sqrt (le_max_left _ _) (hVp n).le).mpr h)
  have hcont (n : ℕ) : Continuous (F n) := by
    unfold F centeredCharacteristic
    have hZ : Continuous (Z n) := (differentiable_logActivityPartition (L n) (A n) (C n) (a n:ℂ)).continuous
    have h1 : Continuous (fun s : ℝ => Complex.exp (-(t n:ℂ)*Complex.I*s)) := by fun_prop
    have h2 : Continuous (fun s : ℝ => Complex.I*s) := by fun_prop
    exact h1.mul ((hZ.comp h2).div_const _)
  have hS (n : ℕ) (x : ℝ) : F n (-x)=(starRingEnd ℂ) (F n x) :=
    reservoir_centered_characteristic_conj (L n) (A n) (C n) (a n) (t n:ℝ) x
  have hFactor (n : ℕ) (s : ℝ) (hs : 0≤s) :
      ∃ R : ℂ, ‖R‖≤(K₀*(b n)^2)*s^3 ∧ F n s=(gaussianChar ((b n)^2) s:ℂ)*Complex.exp R := by
    rw [hbV]
    have h := reservoir_gaussian_actual_factor (Δ n) (L n) (A n) (C n) (a n) s
      (ha n).le hs (hA n) (hsmall n) (hprec n) (hF n)
    simpa only [F,Z,K₀,V,hmean n] using h
  have hDom (n : ℕ) (s : ℝ) (hs : |s|≤δ) : ‖F n s‖≤Real.exp (-(b n*s)^2/4) := by
    obtain ⟨R,hR,hFact⟩ := hFactor n |s| (abs_nonneg _)
    rw [characteristic_norm_to_abs (hS n),hFact]
    have hSafe : (K₀*(b n)^2)*|s|≤(b n)^2/4 := by
      have hD : K₀*|s|≤1/4 := (mul_le_mul_of_nonneg_left hs (show 0≤K₀ by dsimp [K₀]; positivity)).trans hδC
      nlinarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg (b n))]
    have h := gaussianFactor_modulus ((b n)^2) |s| (K₀*(b n)^2) hSafe R hR
    convert h using 2
    rw [mul_pow,sq_abs]
    ring
  have hTail (n : ℕ) (s : ℝ) (hs : δ≤|s|) (hs' : |s|≤Real.pi) :
      ‖F n s‖≤Real.exp (-c*(b n)^2) := by
    have h := centeredCharacteristic_far_angle (Δ n) (L n) (A n) (C n) (a n) δ
      (t n:ℝ) (ha n).le hδ hδπ (hA n) (hFar n) (hF n) s hs hs'
    apply h.trans
    rw [hbV,Real.exp_le_exp]
    unfold c
    have h₀ : 0≤1-Real.cos δ := sub_nonneg.mpr (Real.cos_le_one δ)
    nlinarith only [mul_le_mul_of_nonneg_left (hScale n).2 h₀]
  have hpt := gaussian_rescaled_point_limits F b K₀ δ hδ hb hbInf hS (fun n s hs _ => hFactor n s hs)
  have hi : Integrable (fun x : ℝ => Real.exp (-x^2/4)) := by
    convert integrable_exp_neg_mul_sq (b:=(1/4:ℝ)) (by norm_num) using 2
    ring
  have hInt := rescaled_full_integral F b δ c hδ hδπ hc hb hbInf hcont hDom hTail hpt hi
  rw [gaussMain_integral] at hInt
  have hEq (n : ℕ) :
      b n • (∫ x : ℝ in (-Real.pi)..Real.pi,F n x) =
        ((2*Real.pi:ℝ):ℂ)*((b n:ℂ)*(exactSizeSigned (L n) (A n) (C n) ∅ (a n) (t n)/Z n 0)) := by
    unfold F centeredCharacteristic Z
    simp_rw [Complex.ofReal_natCast,←mul_div_assoc]
    rw [intervalIntegral.integral_div,ordinary_size_circle_inversion]
    simp only [Complex.real_smul]
    ring
  simp_rw [hEq] at hInt
  have hNorm := hInt.div_const (((2*Real.pi:ℝ):ℂ))
  have hp : ((2*Real.pi:ℝ):ℂ)≠0 := by
    exact_mod_cast (show 2*Real.pi≠0 from ne_of_gt (by positivity))
  have hN (n : ℕ) : ((2*Real.pi:ℝ):ℂ)*((b n:ℂ)*
     (exactSizeSigned (L n) (A n) (C n) ∅ (a n) (t n)/Z n 0))/((2*Real.pi:ℝ):ℂ) =
     (b n:ℂ)*(exactSizeSigned (L n) (A n) (C n) ∅ (a n) (t n)/Z n 0) :=
    mul_div_cancel_left₀ _ hp
  simpa only [hN,Z,b,V,Complex.ofReal_div] using hNorm

end JSP960.BookPrivateCavity.SameM.Reservoir
