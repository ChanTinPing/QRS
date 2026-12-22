module

public import BookPrivateCavitySameMReservoirVariance
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
open Set
variable {E K : Type*} [DecidableEq E] [DecidableEq K]

omit [DecidableEq K] in
theorem ordinaryRealMoment_continuous (L : Finset E) (A : Finset K) (C : K→Finset E) (d : ℕ) :
    Continuous (fun a : ℝ => ordinaryRealMoment L A C a d) := by
  unfold ordinaryRealMoment
  apply continuous_finsetSum
  intro I _
  by_cases hI : Compatible A C I
  · simp only [ite_eq_left hI]
    exact continuous_const.mul (continuous_id.pow _)
  · simp only [ite_eq_right hI]
    exact continuous_const

omit [DecidableEq K] in
theorem ordinaryMean_continuous (L : Finset E) (A : Finset K) (C : K→Finset E)
    (Δ : ℕ) (hA : Admissible Δ L A C) :
    ContinuousOn (ordinaryMean L A C) (Ici 0) := by
  unfold ordinaryMean
  apply ContinuousOn.div (ordinaryRealMoment_continuous L A C 1).continuousOn
    (ordinaryRealMoment_continuous L A C 0).continuousOn
  intro a ha
  have h := ordinaryRealMoment_zero_pos L A C Δ hA a ha
  linarith

theorem reservoir_mean_approx (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/16) (hF : ∀ v∈L,Compatible A C {v}) :
    |ordinaryMean L A C a-(L.card:ℝ)*a| ≤ (L.card:ℝ)*a^2*(1+8*(Δ:ℝ)) := by
  have h := logActivityDerivative_error Δ L A C (a:ℂ) 0 a ha hA hsmall hF
    (by simp [Complex.norm_real,abs_of_nonneg ha])
  simp only [Complex.exp_zero,mul_one] at h
  change ‖logDerivative (logActivityPartition L A C (a:ℂ)) 0-
    (L.card:ℂ)*(a:ℂ)/(1+(a:ℂ))‖≤_ at h
  rw [(reservoir_cumulants_mean_variance L A C Δ hA a ha).1] at h
  have he : (↑(ordinaryMean L A C a):ℂ)-(L.card:ℂ)*(a:ℂ)/(1+(a:ℂ))=
      ((ordinaryMean L A C a-(L.card:ℝ)*a/(1+a):ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs] at h
  have hbase : |(L.card:ℝ)*a/(1+a)-(L.card:ℝ)*a|≤(L.card:ℝ)*a^2 := by
    have hI : 0<1+a := by linarith
    have hm : (L.card:ℝ)*a/(1+a)-(L.card:ℝ)*a = -(L.card:ℝ)*a^2/(1+a) := by
      field_simp [hI.ne']
      ring
    rw [hm,abs_div,abs_of_nonneg hI.le,show -(L.card:ℝ)*a^2=-((L.card:ℝ)*a^2) by ring,abs_neg,
      abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hI).mpr
    nlinarith [mul_nonneg (show (0:ℝ)≤L.card by positivity) (pow_nonneg ha 3)]
  have hT := (abs_sub_le (ordinaryMean L A C a) ((L.card:ℝ)*a/(1+a)) ((L.card:ℝ)*a)).trans
    (add_le_add h hbase)
  nlinarith only [hT]

theorem reservoir_saddle_exists (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (ρ : ℝ) (hρ : 0<ρ) (hL : 0<L.card) (hρsmall : ρ*(1+(Δ:ℝ))≤1/128)
    (hA : Admissible Δ L A C) (hF : ∀ v∈L,Compatible A C {v}) :
    ∃ a ∈ Icc (ρ/2) (2*ρ), ordinaryMean L A C a=(L.card:ℝ)*ρ ∧
      |a-ρ|≤4*ρ^2*(1+8*(Δ:ℝ)) := by
  have hLc : (0:ℝ)<L.card := by exact_mod_cast hL
  have hMean (a : ℝ) (ha : 0≤a) (hA2 : a≤2*ρ) :
      |ordinaryMean L A C a-(L.card:ℝ)*a|≤(L.card:ℝ)*a/8 := by
    have h₁ : 0≤1+(Δ:ℝ) := by positivity
    have h₂ := mul_le_mul_of_nonneg_right hA2 h₁
    have hsmall : a*(1+(Δ:ℝ))≤1/16 := by nlinarith
    have h := reservoir_mean_approx Δ L A C a ha hA hsmall hF
    have h₃ : a*(1+8*(Δ:ℝ))≤1/8 := by nlinarith only [h₂,hρsmall,ha]
    have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0≤(L.card:ℝ)*a by positivity)
    nlinarith only [h,h₄]
  have hLo := (abs_le.mp (hMean (ρ/2) (by linarith) (by linarith))).2
  have hHi := (abs_le.mp (hMean (2*ρ) (by linarith) le_rfl)).1
  have hLo' : ordinaryMean L A C (ρ/2)≤(L.card:ℝ)*ρ := by
    nlinarith only [hLo,mul_nonneg hLc.le hρ.le]
  have hHi' : (L.card:ℝ)*ρ≤ordinaryMean L A C (2*ρ) := by
    nlinarith only [hHi,mul_nonneg hLc.le hρ.le]
  have hcont : ContinuousOn (ordinaryMean L A C) (Icc (ρ/2) (2*ρ)) :=
    (ordinaryMean_continuous L A C Δ hA).mono (fun _ ha => le_trans (by linarith) ha.1)
  obtain ⟨a,ha,hAe⟩ := intermediate_value_Icc (show ρ/2≤2*ρ by linarith) hcont ⟨hLo',hHi'⟩
  refine ⟨a,ha,hAe,?_⟩
  have has : 0≤a := le_trans (by linarith) ha.1
  have hsmall : a*(1+(Δ:ℝ))≤1/16 := by
    nlinarith only [mul_le_mul_of_nonneg_right ha.2 (show 0≤1+(Δ:ℝ) by positivity),hρsmall]
  have h := reservoir_mean_approx Δ L A C a has hA hsmall hF
  rw [hAe,←mul_sub,abs_mul,abs_of_nonneg hLc.le,abs_sub_comm] at h
  have h' : (L.card:ℝ)*|a-ρ|≤(L.card:ℝ)*(a^2*(1+8*(Δ:ℝ))) := by nlinarith only [h]
  have h'' := (mul_le_mul_iff_right₀ hLc).mp h'
  have hpow := pow_le_pow_left₀ has ha.2 2
  exact h''.trans (by nlinarith only [mul_le_mul_of_nonneg_right hpow (show 0≤1+8*(Δ:ℝ) by positivity)])

end JSP960.BookPrivateCavity.SameM.Reservoir
