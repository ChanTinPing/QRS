module

public import BookJointSurvivalPaddedAsymptoticUpper
@[expose] public section

/-! The permitted polynomial support width enters only through
cap/(n p). This scalar lemma is what makes the common integer
one-book and two-book cuts simultaneously feasible. -/

namespace JSP960.BookJointSurvival.Timeline
open Filter
open scoped Topology BigOperators Asymptotics

theorem padded_spread_rate_at {n m₀ δ ell σ β A : ℝ}
    (cap steps : ℕ) (hN : 1 ≤ Real.log n) (hn : 0 < n)
    (hM : 0 < m₀-3*(steps:ℝ)) (hNδ : 0 ≤ δ) (hEll : 0 ≤ ell) (hA : 0 ≤ A)
    (hLog : Real.log m₀-Real.log (m₀-3*(steps:ℝ)) ≤ Real.log n)
    (hC : (cap:ℝ) ≤ n^σ) (hδ : δ ≤ (n^β)⁻¹) (hE : ell ≤ A*(Real.log n)^2)
    (hP : n^(σ+β) ≤ n*((m₀-3*(steps:ℝ))/m₀))
    (hD : n^β ≤ n*((m₀-3*(steps:ℝ))/m₀)^2)
    (hM₁ : n^β ≤ m₀-3*(steps:ℝ)) :
    0 ≤ paddedSpreadExponent cap steps n m₀ δ ell ∧
      paddedSpreadExponent cap steps n m₀ δ ell ≤
        (13+2*A)*(Real.log n)^3/(n^β) := by
  let m := m₀-3*(steps:ℝ)
  let p := m/m₀
  let X := n^β
  let q := Real.log n
  have hm₀ : 0 < m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) steps]
  have hp : 0 < p := div_pos hM hm₀
  have hX : 0 < X := Real.rpow_pos_of_pos hn _
  have hq : 1 ≤ q := hN
  have hqZ : 0 ≤ q := by linarith
  have hP' : n^σ*X ≤ n*p := by rw [← Real.rpow_add hn]; exact hP
  have hC' : 8*(cap:ℝ)/(n*p) ≤ 8/X := by
    apply (div_le_div_iff₀ (mul_pos hn hp) hX).mpr
    calc
      _ ≤ (8*(n^σ))*X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num)) hX.le
      _ = 8*((n^σ)*X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP' (by norm_num)
  have hD' : 2*ell/(n*p^2) ≤ 2*A*q^2/X :=
    div_le_div_of_nonneg_left (by positivity) hX hD |>.trans
      (div_le_div_of_nonneg_right (by have h := mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 2); linarith) hX.le)
  have hM' : 3/m ≤ 3/X := div_le_div_of_nonneg_left (by norm_num) hX hM₁
  have hZ : 0 ≤ inducedSpreadLoss cap n p δ ell := inducedLoss_nonneg cap hn hp hNδ hEll
  have hU : inducedSpreadLoss cap n p δ ell ≤ (10+2*A*q^2)/X := by
    unfold inducedSpreadLoss
    have hδ' : 2*δ ≤ 2/X := by simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 2)
    exact (add_le_add (add_le_add hδ' hC') hD').trans_eq (by ring)
  refine ⟨paddedSpreadExponent_nonneg cap steps hn hM hNδ hEll,?_⟩
  have hL0 : 0 ≤ Real.log m₀-Real.log m := by
    apply sub_nonneg.mpr (Real.log_le_log hM _)
    linarith [Nat.cast_nonneg (α:=ℝ) steps]
  change inducedSpreadLoss cap n p δ ell*(Real.log m₀-Real.log m)+3/m ≤ _
  calc
    _ ≤ ((10+2*A*q^2)/X)*q+3/X := by
      exact add_le_add (mul_le_mul hU hLog hL0 (by positivity)) hM'
    _ = (10*q+2*A*q^3+3)/X := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hX.le
      have hq3 : q ≤ q^3 := by
        have hh : 1 ≤ q^2 := one_le_pow₀ hq
        nlinarith only [mul_le_mul_of_nonneg_left hh hqZ]
      have hq1 : 1 ≤ q^3 := hq.trans hq3
      change 10*q+2*A*q^3+3 ≤ (13+2*A)*q^3
      linarith only [hq3,hq1]

theorem log_nat_pow_div_rpow_zero (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => (Real.log (n:ℝ))^k/(n:ℝ)^β) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hβ).tendsto_div_nhds_zero
  simpa only [Function.comp_def,Real.rpow_natCast] using
    h.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)

theorem padded_log_root_error_tends_zero
    (a : ℕ) (m D steps : ℕ → ℕ) (m₀ δ ell : ℕ → ℝ)
    {σ β A K : ℝ} (hβ : 0 < β) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hNum : ∀ᶠ n : ℕ in atTop, 0 < n ∧
      0 < m₀ n-3*(steps n:ℝ) ∧ 0 ≤ δ n ∧ 0 ≤ ell n ∧
      Real.log (m₀ n)-Real.log (m₀ n-3*(steps n:ℝ)) ≤ Real.log n ∧
      (bookSupportCap (m n) a (D n):ℝ) ≤ (n:ℝ)^σ ∧ δ n ≤ ((n:ℝ)^β)⁻¹ ∧
      ell n ≤ A*(Real.log n)^2 ∧ (m n+1:ℝ) ≤ K*Real.log n ∧
      (n:ℝ)^(σ+β) ≤ n*((m₀ n-3*(steps n:ℝ))/m₀ n) ∧
      (n:ℝ)^β ≤ n*((m₀ n-3*(steps n:ℝ))/m₀ n)^2 ∧ (n:ℝ)^β ≤ m₀ n-3*(steps n:ℝ)) :
    Tendsto (fun n => (m n+1:ℝ)*paddedSpreadExponent (bookSupportCap (m n) a (D n)) (steps n)
      n (m₀ n) (δ n) (ell n)) atTop (𝓝 0) := by
  have hLog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop (1:ℝ)
  have h := (log_nat_pow_div_rpow_zero 4 hβ).const_mul (K*(13+2*A))
  rw [mul_zero] at h
  have hf : ∀ᶠ n : ℕ in atTop,
      0 ≤ (m n+1:ℝ)*paddedSpreadExponent (bookSupportCap (m n) a (D n)) (steps n)
        n (m₀ n) (δ n) (ell n) ∧
      (m n+1:ℝ)*paddedSpreadExponent (bookSupportCap (m n) a (D n)) (steps n)
        n (m₀ n) (δ n) (ell n) ≤ (K*(13+2*A))*((Real.log (n:ℝ))^4/(n:ℝ)^β) := by
    filter_upwards [hNum,hLog] with n hN hLn
    obtain ⟨hn,hm,hδ,he,hLog,hCap,hd,hEll,hRoot,hP,hD,hM⟩ := hN
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hS := padded_spread_rate_at (bookSupportCap (m n) a (D n)) (steps n)
      hLn hn' hm hδ he hA hLog hCap hd hEll hP hD hM
    refine ⟨mul_nonneg (by positivity) hS.1,?_⟩
    have H := mul_le_mul hRoot hS.2 hS.1 (by positivity)
    exact H.trans_eq (by ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (hf.mono fun _ hx => hx.1) (hf.mono fun _ hx => hx.2)

theorem padded_cavity_error_product_tends_zero {I : Type*} {l : Filter I}
    {m e ξ : I → ℝ} (hpos : ∀ᶠ i in l, 1 ≤ m i ∧ 0 ≤ e i ∧ 0 ≤ ξ i)
    (he : Tendsto (fun i => m i*e i) l (𝓝 0))
    (hξ : Tendsto (fun i => m i*ξ i) l (𝓝 0)) :
    Tendsto (fun i => m i*paddedCavityError (e i) (Real.exp (ξ i))) l (𝓝 0) := by
  have ht : Tendsto ξ l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hξ
      (hpos.mono fun _ h => h.2.2)
    exact hpos.mono (fun _ h => le_mul_of_one_le_left h.2.2 h.1)
  have hE : Tendsto (fun i => Real.exp (ξ i)) l (𝓝 1) := by
    simpa only [Real.exp_zero,Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp ht
  have hu := (he.add hξ).mul hE
  simp only [zero_add,zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact hpos.mono fun i h => mul_nonneg (by linarith [h.1])
      (paddedCavityError_nonneg h.2.1 (Real.one_le_exp h.2.2))
  · filter_upwards [hpos] with i h
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(ξ i))) (Real.exp_nonneg (ξ i))
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
    have hA : (1+e i)*Real.exp (ξ i)-1 ≤ (e i+ξ i)*Real.exp (ξ i) := by nlinarith only [hh]
    have heq : m i*((e i+ξ i)*Real.exp (ξ i)) =
        (m i*e i+m i*ξ i)*Real.exp (ξ i) := by ring
    exact (mul_le_mul_of_nonneg_left hA (by linarith [h.1])).trans_eq heq

end JSP960.BookJointSurvival.Timeline


