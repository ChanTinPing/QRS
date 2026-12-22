module

public import TrueFourCycleNativeInitialClockScale
@[expose] public section

/-! Explicit scalar envelope for the initial physical defect.
The already named extra edge pays in the (p^5) factor. The
actual private word can cost (3D) per letter, independent of
whether its physical labels repeat. Only one total clock
factorial is used. Constants are deliberately conservative. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 3800000 in
theorem actual_initial_paid_series_polynomial
    {N p D C R : ℝ} (hN : 0≤N) (hp : 0≤p) (hD : 65536≤D) (hC : 0≤C) (hR : 1≤R)
    (hLive : N*p^2≤D) (E M K : ℕ) :
    let α := 240*paidWindowMass D 1
    (∑ b∈Finset.range M,∑ k∈Finset.range K,
      (C*D^3)*(R+(b:ℝ)+(k:ℝ))^E*N^b*p^(5+2*b)*(3*D)^k*
        α^(b+k+1)/(((b+k+1).factorial):ℝ))≤
      (C*D^3*p^5*5)*(R^E*(E.factorial:ℝ)*Real.exp 1)^2*(1+2*D)^1440 := by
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
  have hx : N*p^2*α+3*D*α≤480*Real.log (1+2*D) := by
    have ha := mul_le_mul_of_nonneg_right hLive hα0
    linarith
  have hB : Real.exp 1*(N*p^2*α+3*D*α)≤1440*Real.log (1+2*D) := by
    calc
      _ ≤ Real.exp 1*(480*Real.log (1+2*D)) :=
        mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
      _ ≤ 3*(480*Real.log (1+2*D)) :=
        mul_le_mul_of_nonneg_right ((lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286:ℝ)<3)).le)
          (by positivity)
      _ = _ := by ring
  have hVal : Real.exp (Real.exp 1*(N*p^2*α+3*D*α))≤(1+2*D)^1440 := by
    refine (Real.exp_le_exp.mpr hB).trans_eq ?_
    rw [show (1440:ℝ)*Real.log (1+2*D)=((1440:ℕ):ℝ)*Real.log (1+2*D) by norm_num,
      Real.exp_natCast_mul,Real.exp_log (show 0<1+2*D by positivity)]
  have hA := initial_external_price_series hN hp (show 0≤3*D by positivity) hα0
    (show 0≤C*D^3 by positivity) hR E M K
  refine hA.trans ?_
  have hTerm : C*D^3*p^5*α≤C*D^3*p^5*5 :=
    mul_le_mul_of_nonneg_left hα5 (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hTerm (by positivity)) hVal
    (Real.exp_pos _).le (by positivity)

end
end JSP960.TrueFourCycle

