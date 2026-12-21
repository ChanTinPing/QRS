module

public import BookPrivateCavitySameMReservoirSaddle
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators Topology Interval
open Filter Set MeasureTheory

noncomputable def gaussMain (x : ℝ) : ℂ := (Real.exp (-x^2/2):ℝ)

theorem rescaled_central_integral (F : ℕ→ℝ→ℂ) (b : ℕ→ℝ) (δ : ℝ) (hδ : 0<δ)
    (hb : ∀ n,0<b n) (hbInf : Tendsto b atTop atTop)
    (hF : ∀ n,Continuous (F n))
    (hDom : ∀ n s, |s|≤δ → ‖F n s‖≤Real.exp (-(b n*s)^2/4))
    (hpt : ∀ x : ℝ,Tendsto (fun n => F n (x/b n)) atTop (𝓝 (gaussMain x)))
    (hint : Integrable (fun x : ℝ => Real.exp (-x^2/4))) :
    Tendsto (fun n => b n • (∫ x : ℝ in (-δ)..δ,F n x)) atTop
      (𝓝 (∫ x : ℝ,gaussMain x)) := by
  let B (n : ℕ) := Ioc (-(δ*b n)) (δ*b n)
  let scaled (n : ℕ) (x : ℝ) := F n (x/b n)
  let u (n : ℕ) := (B n).indicator (scaled n)
  have hInt : Tendsto (fun n => ∫ x,u n x) atTop (𝓝 (∫ x : ℝ,gaussMain x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (l:=atTop) (F:=u) (f:=gaussMain)
      (fun x : ℝ => Real.exp (-x^2/4)) ?_ ?_ hint ?_
    · exact Eventually.of_forall fun n => ((hF n).comp (continuous_id.div_const _)).stronglyMeasurable.indicator
        measurableSet_Ioc |>.aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun x => by
        by_cases hx : x∈B n
        · rw [show u n x=scaled n x from indicator_of_mem hx _]
          have he : |x/b n|≤δ := by
            rw [abs_le]
            exact ⟨(le_div_iff₀ (hb n)).mpr (by simpa [mul_comm] using (le_of_lt hx.1)),
              (div_le_iff₀ (hb n)).mpr hx.2⟩
          have h := hDom n (x/b n) he
          have hx' : b n*(x/b n)=x := mul_div_cancel₀ _ (hb n).ne'
          simpa [scaled,hx'] using h
        · rw [show u n x=0 from indicator_of_not_mem hx _,norm_zero]
          positivity
    · apply ae_of_all
      intro x
      apply Tendsto.congr' _ (hpt x)
      filter_upwards [hbInf.eventually_ge_atTop ((|x|+1)/δ)] with n hn
      have hp := (div_le_iff₀ hδ).mp hn
      have hx : x∈B n := ⟨by nlinarith only [neg_abs_le x,hp],by nlinarith only [le_abs_self x,hp]⟩
      exact (indicator_of_mem hx (scaled n)).symm
  have hEq (n : ℕ) : (∫ x,u n x)=b n • ∫ x in (-δ)..δ,F n x := by
    unfold u B scaled
    rw [integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le
      (show -(δ*b n)≤δ*b n by nlinarith [hb n]),
      intervalIntegral.integral_comp_div _ (hb n).ne']
    have h₁ : -(δ*b n)/b n = -δ := by rw [neg_div,mul_div_cancel_right₀ _ (hb n).ne']
    rw [h₁,mul_div_cancel_right₀ _ (hb n).ne']
  simpa only [hEq] using hInt

theorem exp_tail_scaled (b : ℕ→ℝ) (c : ℝ) (hc : 0<c) (hb : ∀ n,0<b n)
    (hInf : Tendsto b atTop atTop) :
    Tendsto (fun n => b n*Real.exp (-c*(b n)^2)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (1/c)/b n) atTop (𝓝 0) := hInf.const_div_atTop _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun n => mul_nonneg (hb n).le (Real.exp_pos _).le
  · exact Eventually.of_forall fun n => by
      have hp : 0<c*(b n)^2 := mul_pos hc (sq_pos_of_pos (hb n))
      have he : c*(b n)^2≤Real.exp (c*(b n)^2) := by linarith [Real.add_one_le_exp (c*(b n)^2)]
      rw [show -c*(b n)^2=-(c*(b n)^2) by ring,Real.exp_neg,inv_eq_one_div]
      have h := div_le_div_of_nonneg_left zero_le_one hp he
      have h' := mul_le_mul_of_nonneg_left h (hb n).le
      have heq : b n*(1/(c*(b n)^2))=(1/c)/b n := by field_simp [hc.ne',(hb n).ne']; ring
      exact h'.trans_eq heq

theorem rescaled_full_integral (F : ℕ→ℝ→ℂ) (b : ℕ→ℝ) (δ c : ℝ)
    (hδ : 0<δ) (hδπ : δ≤Real.pi) (hc : 0<c)
    (hb : ∀ n,0<b n) (hbInf : Tendsto b atTop atTop) (hF : ∀ n,Continuous (F n))
    (hDom : ∀ n s, |s|≤δ → ‖F n s‖≤Real.exp (-(b n*s)^2/4))
    (hTail : ∀ n s, δ≤|s| → |s|≤Real.pi → ‖F n s‖≤Real.exp (-c*(b n)^2))
    (hpt : ∀ x : ℝ,Tendsto (fun n => F n (x/b n)) atTop (𝓝 (gaussMain x)))
    (hint : Integrable (fun x : ℝ => Real.exp (-x^2/4))) :
    Tendsto (fun n => b n • (∫ x : ℝ in (-Real.pi)..Real.pi,F n x)) atTop
      (𝓝 (∫ x : ℝ,gaussMain x)) := by
  let left (n : ℕ) := b n • ∫ x in (-Real.pi)..(-δ), F n x
  let right (n : ℕ) := b n • ∫ x in δ..Real.pi, F n x
  have hTailLower (n : ℕ) :
      ‖∫ x in (-Real.pi)..(-δ),F n x‖≤Real.exp (-c*(b n)^2)*(Real.pi-δ) := by
    rw [←abs_of_nonneg (sub_nonneg.mpr hδπ),show Real.pi-δ = -δ- -Real.pi by ring]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le (by linarith)]
    intro x hx
    have hn : x≤0 := by linarith [hx.2]
    exact hTail n x (by rw [abs_of_nonpos hn]; linarith [hx.2])
      (by rw [abs_of_nonpos hn]; linarith [hx.1])
  have hTailUpper (n : ℕ) :
      ‖∫ x in δ..Real.pi,F n x‖≤Real.exp (-c*(b n)^2)*(Real.pi-δ) := by
    rw [←abs_of_nonneg (sub_nonneg.mpr hδπ)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le hδπ]
    intro x hx
    have hn : 0≤x := le_trans hδ.le hx.1.le
    exact hTail n x (by rw [abs_of_nonneg hn]; exact hx.1.le)
      (by rw [abs_of_nonneg hn]; exact hx.2)
  have hCommon : Tendsto (fun n => b n*Real.exp (-c*(b n)^2)*(Real.pi-δ)) atTop (𝓝 0) := by
    simpa using (exp_tail_scaled b c hc hb hbInf).mul_const (Real.pi-δ)
  have hLeft : Tendsto left atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCommon
      (Eventually.of_forall fun n => norm_nonneg _) (Eventually.of_forall fun n => ?_)
    unfold left
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb n).le,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hTailLower n) (hb n).le
  have hRight : Tendsto right atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCommon
      (Eventually.of_forall fun n => norm_nonneg _) (Eventually.of_forall fun n => ?_)
    unfold right
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb n).le,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hTailUpper n) (hb n).le
  have hMid := rescaled_central_integral F b δ hδ hb hbInf hF hDom hpt hint
  have hFull (n : ℕ) :
      left n + (b n • ∫ x in (-δ)..δ,F n x)+right n = b n • ∫ x in (-Real.pi)..Real.pi,F n x := by
    unfold left right
    rw [←smul_add,←smul_add,intervalIntegral.integral_add_adjacent_intervals
      ((hF n).intervalIntegrable _ _) ((hF n).intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals ((hF n).intervalIntegrable _ _) ((hF n).intervalIntegrable _ _)]
  simpa only [zero_add,add_zero,hFull] using (hLeft.add hMid).add hRight

end JSP960.BookPrivateCavity.SameM.Reservoir
