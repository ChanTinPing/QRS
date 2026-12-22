module

public import TrueFourCycleNativeInitialNumericBound
public import TrueFourCycleNativeInitialAcceptedPrefixAverage
@[expose] public section

/-! Sum the actual initial-brace pricing over the open-link
length and the effective private word. The stopped width is allowed
up to three times the asymptotic row density; no divisibility is assumed. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 3800000 in
theorem actual_initial_paid_series_with_threefold_width
    {N p D C R : ℝ} (hN : 0≤N) (hp : 0≤p) (hD : 65536≤D) (hC : 0≤C) (hR : 1≤R)
    (hLive : N*p^2≤2*D) (E M K : ℕ) :
    let α := 240*paidWindowMass D 1
    (∑ b∈Finset.range M,∑ k∈Finset.range K,
      (C*D^3)*(R+(b:ℝ)+(k:ℝ))^E*N^b*p^(5+2*b)*(9*D)^k*
        α^(b+k+1)/(((b+k+1).factorial):ℝ))≤
      (C*D^3*p^5*5)*(R^E*(E.factorial:ℝ)*Real.exp 1)^2*(1+2*D)^3960 := by
  intro α
  have hD₀ : 0<D := by linarith
  have hαh := actual_initial_chart_clock_parameter hD
  have hαForm : α=5*(48*paidWindowMass D 1) := by unfold α; ring
  have hα0 : 0≤α := by rw [hαForm]; exact mul_nonneg (by norm_num) hαh.1.le
  have hα5 : α≤5 := by rw [hαForm]; linarith [hαh.2.1]
  have hlog : 0≤Real.log (1+2*D) := Real.log_nonneg (by linarith)
  have hDα : D*α=120*Real.log (1+2*D) := by
    unfold α paidWindowMass
    field_simp [hD₀.ne']
    ring
  have hx : N*p^2*α+9*D*α≤1320*Real.log (1+2*D) := by
    have ha := mul_le_mul_of_nonneg_right hLive hα0
    linarith
  have hB : Real.exp 1*(N*p^2*α+9*D*α)≤3960*Real.log (1+2*D) := by
    calc
      _ ≤ Real.exp 1*(1320*Real.log (1+2*D)) :=
        mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
      _ ≤ 3*(1320*Real.log (1+2*D)) :=
        mul_le_mul_of_nonneg_right ((lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286:ℝ)<3)).le)
          (by positivity)
      _ = _ := by ring
  have hVal : Real.exp (Real.exp 1*(N*p^2*α+9*D*α))≤(1+2*D)^3960 := by
    refine (Real.exp_le_exp.mpr hB).trans_eq ?_
    rw [show (3960:ℝ)*Real.log (1+2*D)=((3960:ℕ):ℝ)*Real.log (1+2*D) by norm_num,
      Real.exp_natCast_mul,Real.exp_log (show 0<1+2*D by positivity)]
  have hA := initial_external_price_series hN hp (show 0≤9*D by positivity) hα0
    (show 0≤C*D^3 by positivity) hR E M K
  refine hA.trans ?_
  have hTerm : C*D^3*p^5*α≤C*D^3*p^5*5 :=
    mul_le_mul_of_nonneg_left hα5 (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hTerm (by positivity)) hVal
    (Real.exp_pos _).le (by positivity)

set_option maxHeartbeats 2600000 in
/-- The prefix price for one-open-link-plus-extra and the fixed-host
factorial sum use the same length variable. -/
theorem actual_initial_fixed_host_prefix_series
    {N p D B : ℝ} (hN : 0 ≤ N) (hp : 0 ≤ p) (hD : 65536 ≤ D)
    (hB : 0 ≤ B) (hWidth : B ≤ 3*D) (hDensity : N*p^2 ≤ 2*D)
    (M K : ℕ) :
    let w := paidWindowMass D 1
    (∑ b ∈ Finset.range M, ∑ k ∈ Finset.range K,
      N^b*((b:ℝ)+3)^2*p^(5+2*b)*
        (4*5^(b+1)*(3*((b:ℝ)+1)+2)*(3*B)^k)*
        (D^3*((b:ℝ)+(k:ℝ)+2)^3*((48*w)^(b+k+1)/((b+k+1).factorial:ℝ)))) ≤
      (12*D^3*p^5*5)*(4^6*(6:ℕ).factorial*Real.exp 1)^2*(1+2*D)^3960 := by
  intro w
  have hD₀ : 0 < D := by linarith
  have ht : 0 ≤ 48*w := (actual_initial_chart_clock_parameter hD).1.le
  have hPrice := actual_initial_paid_series_with_threefold_width hN hp hD
    (show (0:ℝ) ≤ 12 by norm_num) (show (1:ℝ) ≤ 4 by norm_num) hDensity 6 M K
  refine le_trans ?_ hPrice
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro k _
  let j := 4+(b:ℝ)+(k:ℝ)
  have hj : 0 ≤ j := by unfold j; positivity
  have hk₀ : (0:ℝ) ≤ (k:ℝ) := by positivity
  have h1 : (b:ℝ)+3 ≤ j := by unfold j; linarith only [hk₀]
  have h2 : 3*((b:ℝ)+1)+2 ≤ 3*j := by unfold j; linarith only [hk₀]
  have h3 : (b:ℝ)+(k:ℝ)+2 ≤ j := by unfold j; linarith only
  have hP : 4*((b:ℝ)+3)^2*(3*((b:ℝ)+1)+2)*((b:ℝ)+(k:ℝ)+2)^3 ≤ 12*j^6 := by
    calc
      _ ≤ 4*j^2*(3*j)*j^3 := by
        exact mul_le_mul (mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) (by norm_num))
          h2 (by positivity) (by positivity))
          (pow_le_pow_left₀ (by positivity) h3 3) (by positivity) (by positivity)
      _ = _ := by ring
  have hK : (3*B)^k ≤ (9*D)^k := by
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hWidth]) _
  have hF : 5^(b+1)*(48*w)^(b+k+1) ≤ (240*w)^(b+k+1) := by
    rw [show 240*w=5*(48*w) by ring,mul_pow (5:ℝ) (48*w)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1:ℝ) ≤ 5 by norm_num) (show b+1 ≤ b+k+1 by omega)) (pow_nonneg ht _)
  have hDen : 0 < ((b+k+1).factorial:ℝ) := by positivity
  have hNon : 0 ≤ N^b*p^(5+2*b)*D^3 := by positivity
  calc
    _ = N^b*p^(5+2*b)*D^3*
        (4*((b:ℝ)+3)^2*(3*((b:ℝ)+1)+2)*((b:ℝ)+(k:ℝ)+2)^3)*
        (3*B)^k * (5^(b+1)*(48*w)^(b+k+1)) / ((b+k+1).factorial:ℝ) := by ring
    _ ≤ N^b*p^(5+2*b)*D^3*(12*j^6)*(9*D)^k*
        (240*w)^(b+k+1)/((b+k+1).factorial:ℝ) :=
      (div_le_div_iff_of_pos_right hDen).mpr (mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hP hNon) hK (by positivity) (by positivity))
        hF (by positivity) (by positivity))
    _ = _ := by ring

end
end JSP960.TrueFourCycle

