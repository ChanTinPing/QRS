module

public import BookPrivateCavitySameMReservoirCropNumerics
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical Filter
open scoped Topology BigOperators

noncomputable def analyticDelta : ℝ := min (Real.pi/2) (1/(1024*Real.exp 1))

theorem analyticDelta_spec : 0<analyticDelta ∧ analyticDelta≤Real.pi ∧
    128*Real.exp 1*analyticDelta≤1/4 ∧ 0<(1-Real.cos analyticDelta)/512 := by
  have hp : 0<Real.pi := Real.pi_pos
  have hE : 0<Real.exp 1 := Real.exp_pos _
  have h1 : 0<analyticDelta := lt_min (by positivity) (by positivity)
  have hπ : analyticDelta≤Real.pi/2 := min_le_left _ _
  have h2 : analyticDelta≤Real.pi := by linarith
  have hD : analyticDelta≤1/(1024*Real.exp 1) := min_le_right _ _
  have h3 := mul_le_mul_of_nonneg_left hD (show 0≤128*Real.exp 1 by positivity)
  have he : 128*Real.exp 1*(1/(1024*Real.exp 1))=(1/8:ℝ) := by field_simp; ring
  rw [he] at h3
  have hc : Real.cos analyticDelta<1 := by simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h2 h1
  exact ⟨h1,h2,h3.trans (by norm_num),by linarith⟩

noncomputable def physicalAnalyticLimit (n : ℝ) : Prop :=
  1≤n ∧ 10*n^(-1/4:ℝ) ≤ 1/128 ∧
  (20:ℝ)*Real.exp 1*n^(-1/4:ℝ) ≤ 1/16 ∧
  (20:ℝ)*(Real.exp 1)^2*n^(-1/4:ℝ) ≤ 1/128 ∧
  (20:ℝ)*n^(-1/4:ℝ) ≤ (1-Real.cos analyticDelta)/512 ∧
  (3:ℝ)*n^(-1/2:ℝ)≤1/2

theorem physical_analytic_eventual : ∀ᶠ n : ℝ in atTop,physicalAnalyticLimit n := by
  have h1 := tendsto_rpow_neg_atTop (y:=(1/4:ℝ)) (by norm_num)
  have h2 := tendsto_rpow_neg_atTop (y:=(1/2:ℝ)) (by norm_num)
  have hOne (C : ℝ) : Tendsto (fun n:ℝ => C*n^(-(1/4):ℝ)) atTop (𝓝 0) := by simpa only [mul_zero] using h1.const_mul C
  have hTwo (C : ℝ) : Tendsto (fun n:ℝ => C*n^(-(1/2):ℝ)) atTop (𝓝 0) := by simpa only [mul_zero] using h2.const_mul C
  have e₁ := (hOne 10).eventually_le_const (show (0:ℝ)<1/128 by norm_num)
  have e₂ := (hOne ((20:ℝ)*Real.exp 1)).eventually_le_const (show (0:ℝ)<1/16 by norm_num)
  have e₃ := (hOne ((20:ℝ)*(Real.exp 1)^2)).eventually_le_const (show (0:ℝ)<1/128 by norm_num)
  have e₄ := (hOne 20).eventually_le_const analyticDelta_spec.2.2.2
  have e₅ := (hTwo 3).eventually_le_const (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),e₁,e₂,e₃,e₄,e₅] with n hn h₁ h₂ h₃ h₄ h₅
  simpa only [physicalAnalyticLimit,neg_div] using And.intro hn ⟨h₁,h₂,h₃,h₄,h₅⟩

theorem fixedK_linear_bound (n : ℝ) (hn : 1≤n) : (3*fixedMaskK n:ℕ)≤(6:ℝ)*n^(1/4:ℝ) := by
  have h := Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith : 0≤n) (1/4:ℝ))
  have hp : 1≤n^(1/4:ℝ) := Real.one_le_rpow hn (by norm_num)
  unfold fixedMaskK
  push_cast
  linarith

theorem physical_analytic_bounds (n a : ℝ) (Δ : ℕ) (hN : physicalAnalyticLimit n) (ha : 0≤a)
    (haU : a≤(13/5:ℝ)*n^(-1/2:ℝ)) (hΔ : (Δ:ℝ)≤6*n^(1/4:ℝ)) :
    a≤1/2 ∧ Real.exp 1*a*(1+(Δ:ℝ))≤1/16 ∧
    (Real.exp 1)^2*a*(Δ:ℝ)≤1/128 ∧
    a*(1+(Δ:ℝ))≤(1-Real.cos analyticDelta)/512 := by
  obtain ⟨hn,hn₁,hn₂,hn₃,hn₄,hn₅⟩ := hN
  have h0 : 0<n := by linarith
  have hx : 1≤n^(1/4:ℝ) := Real.one_le_rpow hn (by norm_num)
  have hY : 1+(Δ:ℝ)≤7*n^(1/4:ℝ) := by linarith only [hx,hΔ]
  have hPow : n^(-1/2:ℝ)*n^(1/4:ℝ)=n^(-1/4:ℝ) := by rw [←Real.rpow_add h0]; norm_num
  have hB : a*(1+(Δ:ℝ))≤20*n^(-1/4:ℝ) := by
    calc
      _ ≤ a*(7*n^(1/4:ℝ)) := mul_le_mul_of_nonneg_left hY ha
      _ ≤ ((13/5:ℝ)*n^(-1/2:ℝ))*(7*n^(1/4:ℝ)) := mul_le_mul_of_nonneg_right haU (by positivity)
      _ = (91/5:ℝ)*n^(-1/4:ℝ) := by rw [show (13/5:ℝ)*n^(-1/2:ℝ)*(7*n^(1/4:ℝ))=(91/5:ℝ)*(n^(-1/2:ℝ)*n^(1/4:ℝ)) by ring,hPow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine ⟨?_,?_,?_,hB.trans hn₄⟩
  · have hh : (13/5:ℝ)*n^(-1/2:ℝ)≤3*n^(-1/2:ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact haU.trans (hh.trans hn₅)
  · have h := mul_le_mul_of_nonneg_left hB (Real.exp_pos 1).le
    nlinarith only [h,hn₂]
  · have h := mul_le_mul_of_nonneg_left hB (sq_nonneg (Real.exp 1))
    nlinarith only [h,hn₃,mul_nonneg (sq_nonneg (Real.exp 1)) ha]

theorem physical_rho_small (n ρ : ℝ) (Δ : ℕ) (hN : physicalAnalyticLimit n) (hρ : 0≤ρ)
    (hρU : ρ≤(13/10:ℝ)*n^(-1/2:ℝ)) (hΔ : (Δ:ℝ)≤6*n^(1/4:ℝ)) :
    ρ*(1+(Δ:ℝ))≤1/128 := by
  obtain ⟨hn,hn₁,_,_,_,_⟩ := hN
  have h0 : 0<n := by linarith
  have hx : 1≤n^(1/4:ℝ) := Real.one_le_rpow hn (by norm_num)
  have hY : 1+(Δ:ℝ)≤7*n^(1/4:ℝ) := by linarith only [hx,hΔ]
  have hPow : n^(-1/2:ℝ)*n^(1/4:ℝ)=n^(-1/4:ℝ) := by rw [←Real.rpow_add h0]; norm_num
  calc
    _ ≤ ρ*(7*n^(1/4:ℝ)) := mul_le_mul_of_nonneg_left hY hρ
    _ ≤ ((13/10:ℝ)*n^(-1/2:ℝ))*(7*n^(1/4:ℝ)) := mul_le_mul_of_nonneg_right hρU (by positivity)
    _ = (91/10:ℝ)*n^(-1/4:ℝ) := by rw [show (13/10:ℝ)*n^(-1/2:ℝ)*(7*n^(1/4:ℝ))=(91/10:ℝ)*(n^(-1/2:ℝ)*n^(1/4:ℝ)) by ring,hPow]
    _ ≤ 10*n^(-1/4:ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := hn₁

open Set
variable {E K : Type*} [DecidableEq E] [DecidableEq K]

theorem physical_saddle_ready (L : Finset E) (A : Finset K) (C : K→Finset E) (t Δ : ℕ)
    (n : ℝ) (hN : physicalAnalyticLimit n) (hΔ : (Δ:ℝ)≤6*n^(1/4:ℝ))
    (hAdm : Admissible Δ L A C) (hF : ∀ e∈L,Compatible A C {e})
    (hL : (29/100:ℝ)*fixedMaskQ n*n^2≤L.card)
    (hLU : (L.card:ℝ)≤2*fixedMaskQ n*n^2)
    (hT : (33/100:ℝ)*fixedMaskQ n*n^(3/2:ℝ)≤t)
    (hTU : (t:ℝ)≤(37/100:ℝ)*fixedMaskQ n*n^(3/2:ℝ)) :
    0<L.card ∧ t≤L.card ∧
    (∃ a : ℝ, ordinaryMean L A C a=(t:ℝ) ∧
      (1/16:ℝ)*n^(-1/2:ℝ)≤a ∧ a≤(13/5:ℝ)*n^(-1/2:ℝ)) := by
  let q := fixedMaskQ n
  have hn := hN.1
  have hn0 : 0<n := by linarith
  have hq : 0<q := Real.rpow_pos_of_pos hn0 _
  have hLp : (0:ℝ)<L.card := lt_of_lt_of_le (by positivity : 0<(29/100:ℝ)*q*n^2) hL
  have hTp : (0:ℝ)<t := lt_of_lt_of_le (by positivity : 0<(33/100:ℝ)*q*n^(3/2:ℝ)) hT
  let ρ := (t:ℝ)/(L.card:ℝ)
  have hρ : 0<ρ := div_pos hTp hLp
  have hPow : n^2*n^(-1/2:ℝ)=n^(3/2:ℝ) := by
    rw [←Real.rpow_two n,←Real.rpow_add hn0]
    norm_num
  have hρLo : (1/8:ℝ)*n^(-1/2:ℝ)≤ρ := by
    apply (le_div_iff₀ hLp).mpr
    have h := mul_le_mul_of_nonneg_left hLU (show 0≤(1/8:ℝ)*n^(-1/2:ℝ) by positivity)
    have he : (1/8:ℝ)*n^(-1/2:ℝ)*(2*q*n^2) = (1/4:ℝ)*q*n^(3/2:ℝ) := by rw [←hPow]; ring
    rw [he] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      hq.le) (Real.rpow_pos_of_pos hn0 _).le).trans hT)
  have hρHi : ρ≤(13/10:ℝ)*n^(-1/2:ℝ) := by
    apply (div_le_iff₀ hLp).mpr
    have h := mul_le_mul_of_nonneg_left hL (show 0≤(13/10:ℝ)*n^(-1/2:ℝ) by positivity)
    have he : (13/10:ℝ)*n^(-1/2:ℝ)*((29/100:ℝ)*q*n^2) = (377/1000:ℝ)*q*n^(3/2:ℝ) := by
      rw [←hPow]
      ring
    rw [he] at h
    exact hTU.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      hq.le) (Real.rpow_pos_of_pos hn0 _).le).trans h)
  have hρs := physical_rho_small n ρ Δ hN hρ.le hρHi hΔ
  have hρ1 : ρ≤1 := by
    have hh := hN.2.2.2.2.2
    have hT : 0≤n^(-1/2:ℝ) := Real.rpow_nonneg hn0.le _
    linarith only [hρHi,hh,hT]
  have hLc : 0<L.card := by exact_mod_cast hLp
  have ht : t≤L.card := by
    have hh := (div_le_iff₀ hLp).mp hρ1
    exact_mod_cast (show (t:ℝ)≤(L.card:ℝ) by simpa [ρ] using hh)
  obtain ⟨a,ha,hMean,_⟩ := reservoir_saddle_exists Δ L A C ρ hρ hLc hρs hAdm hF
  refine ⟨hLc,ht,a,?_,?_,?_⟩
  · rw [hMean]
    unfold ρ
    field_simp
  · linarith [ha.1,hρLo]
  · linarith [ha.2,hρHi]

theorem physical_scalar_growth (n a B D M : ℝ) (hn : 1≤n)
    (ha : (1/16:ℝ)*n^(-1/2:ℝ)≤a)
    (hB : fixedMaskQ n*n/40≤B) (hD : (fixedMaskQ n)^2*n^2/320≤D)
    (hM : (29/100:ℝ)*fixedMaskQ n*n^2≤M) :
    (1/5120:ℝ)*n^(1/16:ℝ)≤a*B ∧ (1/5120:ℝ)*n^(1/16:ℝ)≤a*D ∧
      (29/1600:ℝ)*n^(17/16:ℝ)≤M*a := by
  have hn0 : 0<n := by linarith
  have hq : 0<fixedMaskQ n := Real.rpow_pos_of_pos hn0 _
  have ha0 : 0≤a := (show 0≤(1/16:ℝ)*n^(-1/2:ℝ) by positivity).trans ha
  have hb : (1/16:ℝ)*n^(-1/2:ℝ)*(fixedMaskQ n*n/40)≤a*B :=
    mul_le_mul ha hB (by positivity) ha0
  have hd : (1/16:ℝ)*n^(-1/2:ℝ)*((fixedMaskQ n)^2*n^2/320)≤a*D :=
    mul_le_mul ha hD (by positivity) ha0
  have hm : ((29/100:ℝ)*fixedMaskQ n*n^2)*((1/16:ℝ)*n^(-1/2:ℝ))≤M*a :=
    mul_le_mul hM ha (by positivity) ((show 0≤(29/100:ℝ)*fixedMaskQ n*n^2 by positivity).trans hM)
  have hP := fixed_mask_power_identities n hn0
  have h₁ : (1/16:ℝ)*n^(-1/2:ℝ)*(fixedMaskQ n*n/40)=(1/640:ℝ)*n^(1/16:ℝ) := by
    rw [show fixedMaskQ n*n/40=n^(9/16:ℝ)/40 by rw [hP.1],
      show (1/16:ℝ)*n^(-1/2:ℝ)*(n^(9/16:ℝ)/40)=(1/640:ℝ)*(n^(-1/2:ℝ)*n^(9/16:ℝ)) by ring,
      ←Real.rpow_add hn0]
    norm_num
  have h₂ : (1/16:ℝ)*n^(-1/2:ℝ)*((fixedMaskQ n)^2*n^2/320)=(1/5120:ℝ)*n^(5/8:ℝ) := by
    rw [hP.2.2.1,
      show (1/16:ℝ)*n^(-1/2:ℝ)*(n^(9/8:ℝ)/320)=(1/5120:ℝ)*(n^(-1/2:ℝ)*n^(9/8:ℝ)) by ring,
      ←Real.rpow_add hn0]
    norm_num
  have h₃ : ((29/100:ℝ)*fixedMaskQ n*n^2)*((1/16:ℝ)*n^(-1/2:ℝ))=(29/1600:ℝ)*n^(17/16:ℝ) := by
    rw [show (29/100:ℝ)*fixedMaskQ n*n^2=(29/100:ℝ)*(fixedMaskQ n*n^2) by ring,hP.2.1,
      show (29/100:ℝ)*n^(25/16:ℝ)*((1/16:ℝ)*n^(-1/2:ℝ))=(29/1600:ℝ)*(n^(25/16:ℝ)*n^(-1/2:ℝ)) by ring,
      ←Real.rpow_add hn0]
    norm_num
  rw [h₁] at hb
  rw [h₂] at hd
  rw [h₃] at hm
  exact ⟨(mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans hb,
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) (by norm_num)).trans hd,hm⟩

end JSP960.BookPrivateCavity.SameM.Reservoir

