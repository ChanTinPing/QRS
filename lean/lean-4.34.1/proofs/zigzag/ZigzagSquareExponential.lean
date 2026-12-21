module

public import ZigzagMarkCubic
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

/-! A square-exponential bound from the signed subgaussian moments of a
finite sum. This is the analytic bound for off-diagonal vertex fields. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {Ω : Type*} [Fintype Ω]

private theorem even_term_exp (x : ℝ) (k : ℕ) : x^(2*k)/(2*k).factorial ≤ exp x+exp (-x) := by
  have h := Real.sum_le_exp_of_nonneg (abs_nonneg x) (2*k+1)
  have t := single_le_sum (f:=fun i => |x|^i/i.factorial) (fun _ _ => by positivity)
    (mem_range.mpr (Nat.lt_succ_self (2*k)))
  rw [pow_mul,sq_abs,← pow_mul] at t
  refine (t.trans h).trans ?_
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos (le_of_not_ge hx)]; exact le_add_of_nonneg_left (exp_pos _).le

private theorem factorial_even_le (k : ℕ) : (2*k).factorial ≤ k.factorial*(2*k)^k := by
  have eq := Nat.factorial_mul_descFactorial (n:=2*k) (k:=k) (by omega)
  rw [show 2*k-k=k by omega] at eq
  rw [← eq]
  exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

theorem squareExponential_series_term (μ f : Ω → ℝ) (nn : ∀ a, 0 ≤ μ a) {c ρ : ℝ}
    (hc : 0 < c) (hρ : 0 ≤ ρ)
    (mgf : ∀ t : ℝ, markMean μ (fun a => exp (t*f a)) ≤ exp (c*t^2/2)) {k : ℕ} (hk : 0 < k) :
    ∑ a, μ a*((ρ*(f a)^2)^k/k.factorial) ≤ 2*(exp 1*ρ*c)^k := by
  let t := sqrt (2*(k:ℝ)/c)
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have pos : 0 < t := sqrt_pos.2 (by positivity)
  have tsq : t^2 = 2*(k:ℝ)/c := sq_sqrt (by positivity)
  let M := markMean μ (fun a => (f a)^(2*k))
  have row : M*t^(2*k)/(2*k).factorial ≤ 2*exp k := by
    have a₀ := mgf t
    have a₁ := mgf (-t)
    have cc : c*(2*(k:ℝ)/c)/2=(k:ℝ) := by field_simp [hc.ne']
    rw [neg_sq,tsq,cc] at a₁
    rw [tsq,cc] at a₀
    calc
      _ = ∑ a, μ a*((t*f a)^(2*k)/(2*k).factorial) := by
        unfold M markMean
        simp only [div_eq_mul_inv,mul_pow,sum_mul]
        refine sum_congr rfl fun a _ => ?_
        ring
      _ ≤ ∑ a, μ a*(exp (t*f a)+exp (-(t*f a))) := sum_le_sum
        fun a _ => mul_le_mul_of_nonneg_left (even_term_exp (t*f a) k) (nn a)
      _ ≤ _ := by
        simp only [mul_add,sum_add_distrib,← neg_mul]
        change markMean μ (fun a => exp (t*f a)) + markMean μ (fun a => exp ((-t)*f a)) ≤ _
        linarith
  have fac : 0 < ((2*k).factorial:ℝ) := by positivity
  have tpow : t^(2*k) = (2*(k:ℝ)/c)^k := by rw [pow_mul,tsq]
  have moment : M ≤ 2*exp k*((2*k).factorial:ℝ)/(2*(k:ℝ)/c)^k := by
    rw [tpow] at row
    exact (le_div_iff₀ (by positivity)).mpr ((div_le_iff₀ fac).mp row)
  have fac_le : ((2*k).factorial:ℝ) ≤ k.factorial*(2*(k:ℝ))^k := by
    exact_mod_cast factorial_even_le k
  have ratio : (2*(k:ℝ))^k/(2*(k:ℝ)/c)^k=c^k := by
    rw [← div_pow,div_div_cancel₀ (by positivity : 2*(k:ℝ) ≠ 0)]
  calc
    _ = (ρ^k/k.factorial)*M := by
      unfold M markMean
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_pow,← pow_mul]
      ring
    _ ≤ (ρ^k/k.factorial)*(2*exp k*((k.factorial:ℝ)*(2*(k:ℝ))^k)/(2*(k:ℝ)/c)^k) :=
      mul_le_mul_of_nonneg_left (moment.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left fac_le (by positivity)) (by positivity))) (by positivity)
    _ = (ρ^k/k.factorial)*(2*exp k*(k.factorial:ℝ)*c^k) := by
      have h : (k.factorial:ℝ)*(2*(k:ℝ))^k/(2*(k:ℝ)/c)^k = k.factorial*c^k := by rw [mul_div_assoc,ratio]
      rw [mul_assoc (2*exp (k:ℝ)),mul_div_assoc,h]
    _ = _ := by
      rw [mul_pow,mul_pow,← exp_natCast_mul,mul_one]
      field_simp

/-- Positive square-exponential moments converge to one when their
coefficient times the variance proxy tends to zero. -/
theorem squareExponential_le (μ f : Ω → ℝ) (nn : ∀ a, 0 ≤ μ a) (total : ∑ a, μ a = 1) {c ρ : ℝ}
    (hc : 0 < c) (hρ : 0 ≤ ρ) (small : exp 1*ρ*c < 1)
    (mgf : ∀ t : ℝ, markMean μ (fun a => exp (t*f a)) ≤ exp (c*t^2/2)) :
    markMean μ (fun a => exp (ρ*(f a)^2)) ≤ 1 + 2*(exp 1*ρ*c)/(1-exp 1*ρ*c) := by
  let r := exp 1*ρ*c
  let f₀ (k : ℕ) := ∑ a, μ a*((ρ*(f a)^2)^k/k.factorial)
  have series : HasSum f₀ (markMean μ (fun a => exp (ρ*(f a)^2))) := by
    simpa only [markMean,f₀,← exp_eq_exp_ℝ] using
      (hasSum_sum (s:=(univ : Finset Ω)) (fun a _ => (NormedSpace.expSeries_div_hasSum_exp (ρ*(f a)^2)).mul_left (μ a)))
  have geo := hasSum_geometric_of_lt_one (show 0 ≤ r by unfold r; positivity) small
  have geoTail : HasSum (fun k : ℕ => 2*r*r^k) (2*r/(1-r)) := by
    simpa only [div_eq_mul_inv,one_mul] using geo.mul_left (2*r)
  have h₀ : f₀ 0 = 1 := by simp only [f₀,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one,total]
  have htail := series.summable.comp_injective Nat.succ_injective
  have lim : (∑' k : ℕ, f₀ (k+1)) ≤ 2*r/(1-r) := by
    rw [← geoTail.tsum_eq]
    exact htail.tsum_le_tsum (fun k => by
      have h := squareExponential_series_term μ f nn hc hρ mgf (Nat.zero_lt_succ k)
      change f₀ (k+1) ≤ 2*r^(k+1) at h
      simpa only [pow_succ',← mul_assoc] using h) geoTail.summable
  rw [← series.tsum_eq,series.summable.tsum_eq_zero_add,h₀]
  exact add_le_add le_rfl lim

end Response.Zigzag.Replica.FibreRepair
