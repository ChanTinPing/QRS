module

public import CriticalQueryTrueResidualForestNativeCoreExactQuota
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

theorem forest_native_core_budget_power (t c q lam B C : ℝ)
    (ht : 1≤t) (hc : 1≤c) (hB : 0≤B)
    (hqL : 1/(c*t^12)≤q) (hqU : q≤c/t^12) (hl : t^12/c≤lam)
    (hBmax : B≤c*t^2) (hCmax : C≤c*t^12)
    (hgap : 1/(c*t^3)≤1-q*lam) :
    q*B+(16*C/(q*lam^3))/(1-q*lam)≤(c^2+16*c^6)/t^9 := by
  have ht0 : 0<t := by linarith
  have hc0 : 0<c := by linarith
  have hq : 0<q := (show 0<1/(c*t^12) by positivity).trans_le hqL
  have hlam : 0<lam := (show 0<t^12/c by positivity).trans_le hl
  have hg : 0<1-q*lam := (show 0<1/(c*t^3) by positivity).trans_le hgap
  have h1 : q*B≤c^2/t^10 := by
    refine (mul_le_mul hqU hBmax hB (by positivity)).trans_eq ?_
    field_simp
    ring
  have h2 : (16*C/(q*lam^3))/(1-q*lam)≤16*c^6/t^9 := by
    calc
      (16*C/(q*lam^3))/(1-q*lam) =
          16*C/((q*lam^3)*(1-q*lam)) := by rw [div_div]
      _ ≤ (16*(c*t^12))/(((1/(c*t^12))*(t^12/c)^3)*(1/(c*t^3))) := by
        refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hCmax (by norm_num)) (by positivity) ?_
        exact mul_le_mul (mul_le_mul hqL (pow_le_pow_left₀ (by positivity) hl 3)
          (by positivity) hq.le) hgap (by positivity) (by positivity)
      _ = _ := by field_simp; ring
  have h3 : c^2/t^10≤c^2/t^9 := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ ht (by omega))
  exact (add_le_add (h1.trans h3) h2).trans_eq (by ring)

theorem forest_native_core_timescale_tuned (t c k μ : ℝ)
    (hc : 1≤c) (ht : 16*c^2≤t) (hk : t^12/c≤k) (hμ : μ≤c*t^3) :
    μ-k*(1/t^4)^2/8≤ -t^4/(16*c) := by
  have hc0 : 0<c := by linarith
  have ht0 : 0<t := lt_of_lt_of_le (by positivity) ht
  have h := mul_le_mul_of_nonneg_right hk (show 0≤(1/t^4)^2/8 by positivity)
  have he : t^12/c*((1/t^4)^2/8)=t^4/(8*c) := by field_simp; ring
  have he' : t^12/c*((1/t^4)^2/8) ≤ k*(1/t^4)^2/8 := by
    simpa only [mul_div_assoc] using h
  rw [he] at he'
  have h' : c*t^3≤t^4/(16*c) := by
    apply (le_div_iff₀ (by positivity : 0<16*c)).mpr
    have hh := mul_le_mul_of_nonneg_right ht (show 0≤t^3 by positivity)
    nlinarith only [hh]
  have heq : t^4/(8*c)=2*(t^4/(16*c)) := by field_simp; ring
  rw [heq] at he'
  rw [neg_div]
  exact (sub_le_sub hμ he').trans (by linarith only [h'])

#print axioms forest_native_core_timescale_tuned
#print axioms forest_native_core_budget_power
end
end JSP960.CriticalQuery.FixedSample
