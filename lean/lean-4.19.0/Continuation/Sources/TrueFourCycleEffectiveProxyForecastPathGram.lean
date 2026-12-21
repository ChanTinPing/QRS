module

public import TrueFourCycleEffectiveProxyForecastCenterDerivative
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators
noncomputable section

variable {V : Type*} [Fintype V]

/-- Symmetry makes row control enough for the centered quadratic sum;
there is no spectral hypothesis in this finite step. -/
theorem effective_proxy_forecast_quadratic_le
    (B : V → V → ℝ) (s : V → ℝ) (W : ℝ)
    (hB : ∀ i j,B i j=B j i) (hW : ∀ i, (∑ j,|B i j|)≤W) :
    |∑ i,∑ j,s i*B i j*s j| ≤ W*(∑ i,(s i)^2) := by
  have h (i j : V) :
      |s i*B i j*s j| ≤ (|B i j|/2)*((s i)^2+(s j)^2) := by
    have H : |s i| * |s j|≤((s i)^2+(s j)^2)/2 := by
      nlinarith only [sq_nonneg (|s i|-|s j|),sq_abs (s i),sq_abs (s j)]
    calc
      _ = |B i j| * (|s i| * |s j|) := by rw [abs_mul,abs_mul]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left H (abs_nonneg _)).trans_eq (by ring)
  have hT :
      (∑ i,∑ j,(|B i j|/2)*(s j)^2)=(∑ i,∑ j,(|B i j|/2)*(s i)^2) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hB j i]
  have hF :
      (∑ i,∑ j,(|B i j|/2)*(s i)^2) ≤ (W/2)*(∑ i,(s i)^2) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    calc
      _ = ((∑ j,|B i j|)/2)*(s i)^2 := by
        simp only [←div_mul_eq_mul_div,←sum_div,←sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hW i) (by norm_num)) (sq_nonneg _)
  calc
    _ ≤ ∑ i,∑ j,|s i*B i j*s j| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i,∑ j,(|B i j|/2)*((s i)^2+(s j)^2) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ ≤ _ := by
      simp only [mul_add,sum_add_distrib,hT]
      linarith only [hF]

/-- The unrestricted three-path sum is exactly the quadratic of the
centered row totals. -/
theorem effective_proxy_forecast_unrestricted_path
    (B : V → V → ℝ) (hB : ∀ i j,B i j=B j i) :
    (∑ a,∑ b,∑ c,∑ d,markPath B a b c d) =
      ∑ b,∑ c,(∑ a,B b a)*B b c*(∑ d,B c d) := by
  rw [sum_comm]
  refine sum_congr rfl fun b _=> ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _=> ?_
  unfold markPath
  simp_rw [←mul_sum,hB _ b,←sum_mul]

end
end JSP960.TrueFourCycle
