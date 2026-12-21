module

public import BookJointSurvivalNormalizedUpper
@[expose] public section

/-! Numerically sufficient convergence conditions for the explicit
two-book upper. They retain a uniform bracket before passing to a
family of seeds and never invoke independent events at the cutoff. -/

namespace JSP960.BookJointSurvival.Timeline
open Filter
open scoped Topology

theorem nonnegative_variable_power_le_base {y : ℝ} (hy : 0 ≤ y) (hy₁ : y ≤ 1) (m : ℕ) :
    y^(m+1) ≤ y := by
  rw [pow_succ]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hy hy₁) hy

theorem germ_variable_powers_to_zero {I : Type*} {l : Filter I} {Y A : I → ℝ} {r : I → ℕ}
    (hy : ∀ᶠ i in l, 0 ≤ Y i ∧ Y i ≤ 1) (hA : ∀ᶠ i in l, 0 ≤ A i)
    (h : Tendsto (fun i => A i * Y i) l (𝓝 0)) :
    Tendsto (fun i => A i * (Y i)^(r i+1)) l (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [hy,hA] with i hi ha
    exact mul_nonneg ha (pow_nonneg hi.1 _)
  · filter_upwards [hy,hA] with i hi ha
    exact mul_le_mul_of_nonneg_left (nonnegative_variable_power_le_base hi.1 hi.2 (r i)) ha

theorem stopped_ledger_bracket_tends_one {I : Type*} {l : Filter I}
    (C eta X Y Z R M : I → ℝ) (r : I → ℕ)
    (hη : ∀ᶠ i in l, 0 ≤ eta i) (hY : ∀ᶠ i in l, 0 ≤ Y i ∧ Y i ≤ 1)
    (hZ : ∀ᶠ i in l, 0 ≤ Z i ∧ Z i ≤ 1) (hM : ∀ᶠ i in l, 0 ≤ M i)
    (hC : Tendsto C l (𝓝 1)) (hηr : Tendsto (fun i => (r i:ℝ)*eta i) l (𝓝 0))
    (hX : Tendsto X l (𝓝 0)) (hMY : Tendsto (fun i => M i*Y i) l (𝓝 0))
    (hZt : Tendsto Z l (𝓝 0)) (hR : Tendsto R l (𝓝 0)) :
    Tendsto (fun i => C i *((1+eta i)^(r i)*(1+ X i/(1-X i))+
      M i*(Y i)^(r i+1)+(Z i)^(r i+1)+R i)) l (𝓝 1) := by
  have hE : Tendsto (fun i => Real.exp ((r i:ℝ)*eta i)) l (𝓝 1) := by
    rw [← Real.exp_zero]
    exact Real.continuous_exp.continuousAt.tendsto.comp hηr
  have hP : Tendsto (fun i => (1+eta i)^(r i)) l (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
    · filter_upwards [hη] with i hi
      exact one_le_pow₀ (by linarith) 
    · filter_upwards [hη] with i hi
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (by simpa only [add_comm] using Real.add_one_le_exp (eta i)) _
  have h1 : Tendsto (fun i => 1-X i) l (𝓝 (1:ℝ)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1:ℝ))).sub hX)
  have hT : Tendsto (fun i => 1+X i/(1-X i)) l (𝓝 (1:ℝ)) := by
    have hRaw := ((tendsto_const_nhds (x := (1:ℝ))).add
      (hX.div h1 (by norm_num)))
    simp only [zero_div,add_zero] at hRaw
    exact hRaw
  have hY' := germ_variable_powers_to_zero (r:=r) hY hM hMY
  have hZ' : Tendsto (fun i => (Z i)^(r i+1)) l (𝓝 0) := by
    have h := germ_variable_powers_to_zero (r:=r) (A := fun _ => (1:ℝ)) hZ
      (Eventually.of_forall fun _ => zero_le_one) (by simpa only [one_mul] using hZt)
    simpa only [one_mul] using h
  simpa only [mul_one,add_zero] using hC.mul ((((hP.mul hT).add hY').add hZ').add hR)

theorem bounded_below_ledger_threshold {I : Type*} {l : Filter I}
    {E scale B : I → ℝ} (hB : Tendsto B l (𝓝 1))
    (hscale : ∀ᶠ i in l, 0 ≤ scale i)
    (h : ∀ᶠ i in l, E i ≤ B i * scale i)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in l, E i ≤ (1+δ)*scale i := by
  have hh := hB.eventually_lt_const (show 1 < 1+δ by linarith)
  filter_upwards [h,hscale,hh] with i hE hS hBi
  exact hE.trans (mul_le_mul_of_nonneg_right hBi.le hS)

end JSP960.BookJointSurvival.Timeline

