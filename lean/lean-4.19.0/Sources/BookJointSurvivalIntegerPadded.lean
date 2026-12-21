module

public import BookJointSurvivalPaddedRates
public import BookSingleSurvivalIntegerCut
@[expose] public section

/-! Keep the lower proof's exact chosen accepted-step integer index.
There is no floor mismatch between the upper witness sum and the
lower direct path queries. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut Filter
open scoped Topology Asymptotics

noncomputable def sharedCutEta : ℝ := 1/10000000000

noncomputable def lowerCommonSteps (n : ℕ) : ℕ := JSP960.BookSingleSurvival.IntegerCut.actualCut sharedCutEta n
noncomputable def lowerCommonM₀ (n : ℕ) : ℝ := (n.choose 2:ℝ)
noncomputable def lowerCommonP (n : ℕ) : ℝ := actualFraction sharedCutEta n
noncomputable def lowerCommonD (n : ℕ) : ℝ := actualCodegreeTarget sharedCutEta n
noncomputable def lowerCommonEll (n : ℕ) : ℝ := 1728*(Real.log n)^2

theorem sharedCutEta_lower_admissible : 0 < sharedCutEta ∧ 55*sharedCutEta < (1:ℝ)/2 := by
  norm_num [sharedCutEta]

theorem eventual_const_rpow_absorption {c a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^a ≤ (n:ℝ)^b := by
  have hc := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop c
  filter_upwards [hc,eventually_ge_atTop (1:ℕ)] with n hn hn1
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hnp.le a)
  change c*(n:ℝ)^a ≤ (n:ℝ)^(b-a)*(n:ℝ)^a at hh
  rwa [← Real.rpow_add hnp,sub_add_cancel] at hh

theorem lower_integer_cut_padding_rates
    (m D : ℕ → ℕ) (δ : ℕ → ℝ) {u K : ℝ} (hu : 0 < u) (hK : 0 ≤ K)
    (hRoots : ∀ᶠ n : ℕ in atTop, (m n+1:ℝ) ≤ K*Real.log n)
    (hCap : ∀ᶠ n : ℕ in atTop, (bookSupportCap (m n) 4 (D n):ℝ) ≤ (n:ℝ)^(1/500:ℝ))
    (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u)) :
    let ξ := fun n => paddedSpreadExponent (bookSupportCap (m n) 4 (D n))
      (lowerCommonSteps n) n (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
    let η := fun n => bookPaddedEta n (m n) 4 (D n) (lowerCommonSteps n)
      u (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
    Tendsto (fun n => (m n+1:ℝ)*ξ n) atTop (𝓝 0) ∧
    Tendsto (fun n => (m n+1:ℝ)*η n) atTop (𝓝 0) ∧
    Tendsto (fun n => (m n:ℝ)*η n) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.exp (ξ n)) atTop (𝓝 1) := by
  intro ξ η
  let b := min u sharedCutEta
  have hη0 := sharedCutEta_lower_admissible.1
  have hη1 : sharedCutEta ≤ (1:ℝ)/2 := by norm_num [sharedCutEta]
  have hb : 0 < b := lt_min hu hη0
  have hξN : ∀ᶠ n : ℕ in atTop, 0 ≤ ξ n := by
    filter_upwards [eventually_ge_atTop (12:ℕ),hδ] with n hn hδn
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨hM,_,_⟩ := integer_cut_log_and_edges hη0.le hη1 hn
    have hm : 0 < lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ) :=
      (Real.rpow_pos_of_pos hn' _).trans_le hM
    refine paddedSpreadExponent_nonneg _ _ hn' hm hδn.1 ?_
    unfold lowerCommonEll
    positivity
  have hξ : Tendsto (fun n => (m n+1:ℝ)*ξ n) atTop (𝓝 0) := by
    apply padded_log_root_error_tends_zero (σ := (1/500:ℝ)) (β := b) (A := 1728) (K := K)
      4 m D lowerCommonSteps lowerCommonM₀ δ lowerCommonEll hb (by norm_num) hK
    filter_upwards [hRoots,hCap,hδ,eventually_ge_atTop (12:ℕ)] with n hMn hc hδn hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    obtain ⟨hM,_,hLg'⟩ := integer_cut_log_and_edges hη0.le hη1 hn
    obtain ⟨hp,_,hD,_⟩ := integer_cut_polynomial_corridor hη0.le hη1 hn
    have hm : 0 < lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ) :=
      (Real.rpow_pos_of_pos hn' _).trans_le hM
    have hl := Real.log_nonneg hn₁
    have hb₁ : b ≤ u := min_le_left ..
    have hb₂ : b ≤ sharedCutEta := min_le_right ..
    refine ⟨by omega,hm,hδn.1,by unfold lowerCommonEll; positivity,?_,hc,?_,le_rfl,hMn,?_,?_,?_⟩
    · exact hLg'.trans (by linarith [hl])
    · rw [← Real.rpow_neg hn'.le]
      exact hδn.2.trans (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith))
    · change (n:ℝ)^((1/500:ℝ)+b) ≤ n*actualFraction sharedCutEta n
      calc
        _ ≤ (n:ℝ)^(1+(sharedCutEta-1/2)) :=
          Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith [hη0,hb₂])
        _ = (n:ℝ)*(n:ℝ)^(sharedCutEta-1/2) := by rw [Real.rpow_add hn',Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp hn'.le
    · exact (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith [hb₂,hη0])).trans hD
    · exact (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith [hb₂,hη1])).trans hM
  have he : Tendsto (fun n : ℕ => (m n+1:ℝ)*(3*(n:ℝ)^(-u/4))) atTop (𝓝 0) := by
    have h := (log_nat_pow_div_rpow_zero 1 (show 0 < u/4 by linarith)).const_mul (3*K)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · exact Eventually.of_forall (fun _ => by positivity)
    · filter_upwards [hRoots,eventually_ge_atTop (1:ℕ)] with n hm hn
      have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hh := mul_le_mul_of_nonneg_right hm (show 0 ≤ 3*(n:ℝ)^(-u/4) by positivity)
      rw [show -u/4 = -(u/4) by ring,Real.rpow_neg hnp.le] at hh
      rw [show -u/4 = -(u/4) by ring,Real.rpow_neg hnp.le,pow_one]
      exact hh.trans_eq (by ring)
  have hη : Tendsto (fun n => (m n+1:ℝ)*η n) atTop (𝓝 0) := by
    apply padded_cavity_error_product_tends_zero (m := fun n => (m n+1:ℝ))
      (e := fun n => 3*(n:ℝ)^(-u/4)) (ξ := ξ) ?_ he hξ
    exact hξN.mono (fun n hh => ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (m n)],by positivity,hh⟩)
  have hη' : Tendsto (fun n => (m n:ℝ)*η n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hη ?_ ?_
    · filter_upwards [hξN] with n hn
      exact mul_nonneg (by positivity) (paddedCavityError_nonneg (by positivity) (Real.one_le_exp hn))
    · filter_upwards [hξN] with n hn
      exact mul_le_mul_of_nonneg_right (by linarith) (paddedCavityError_nonneg (by positivity) (Real.one_le_exp hn))
  have hξ' : Tendsto ξ atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hξ hξN ?_
    exact hξN.mono (fun n hn => le_mul_of_one_le_left hn (by linarith [Nat.cast_nonneg (α:=ℝ) (m n)]))
  have hS : Tendsto (fun n => Real.exp (ξ n)) atTop (𝓝 1) := by
    simpa only [Real.exp_zero,Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hξ'
  exact ⟨hξ,hη,hη',hS⟩

end JSP960.BookJointSurvival.Timeline


