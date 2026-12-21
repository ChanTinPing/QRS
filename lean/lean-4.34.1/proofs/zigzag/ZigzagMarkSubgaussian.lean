module

public import ZigzagSquareExponential
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
@[expose] public section

/-! A finite-product Hoeffding bound for the centered marked fields. -/
open Finset Real Set
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {Ω : Type*} [Fintype Ω]

theorem markMean_exp_le (μ f : Ω → ℝ) (nn : ∀ a, 0 ≤ μ a) (total : ∑ a, μ a = 1)
    (centered : markMean μ f = 0) {A : ℝ} (an : 0 ≤ A) (bound : ∀ a, |f a| ≤ A) (t : ℝ) :
    markMean μ (fun a => exp (t*f a)) ≤ exp (A^2*t^2/2) := by
  let B := |t| * A
  have Bn : 0 ≤ B := mul_nonneg (abs_nonneg _) an
  have h₀ (a : Ω) : |t*f a| ≤ B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bound a) (abs_nonneg _)
  have Bsq : B^2 = A^2*t^2 := by unfold B; rw [mul_pow,sq_abs,mul_comm]
  by_cases z : B = 0
  · rw [← Bsq,z]
    have e (a : Ω) : t*f a = 0 := abs_eq_zero.mp (le_antisymm ((h₀ a).trans_eq z) (abs_nonneg _))
    simp [markMean,e,total]
  have Bp : 0 < B := lt_of_le_of_ne Bn (Ne.symm z)
  let α (a : Ω) := (B-t*f a)/(2*B)
  let β (a : Ω) := (B+t*f a)/(2*B)
  have sec (a : Ω) : exp (t*f a) ≤ α a*exp (-B)+β a*exp B := by
    have h := abs_le.mp (h₀ a)
    have αn : 0 ≤ α a := div_nonneg (by linarith [h.2]) (by positivity)
    have βn : 0 ≤ β a := div_nonneg (by linarith [h.1]) (by positivity)
    have one : α a+β a = 1 := by unfold α β; field_simp [z]; ring
    have map : α a*(-B)+β a*B = t*f a := by unfold α β; field_simp [z]; ring
    have e := convexOn_exp.2 (Set.mem_univ (-B)) (Set.mem_univ B) αn βn one
    change exp (α a*(-B)+β a*B) ≤ α a*exp (-B)+β a*exp B at e
    rwa [map] at e
  have sumsec : (∑ a, μ a*(α a*exp (-B)+β a*exp B)) = cosh B := by
    have conv (a : Ω) : μ a*(α a*exp (-B)+β a*exp B) =
        μ a*cosh B+(μ a*f a)*(t*(exp B-exp (-B))/(2*B)) := by
      unfold α β
      rw [cosh_eq]
      field_simp [z]
      ring
    rw [sum_congr rfl (fun a _ => conv a),sum_add_distrib,← sum_mul,← sum_mul,total,one_mul]
    change cosh B + markMean μ f*(t*(exp B-exp (-B))/(2*B)) = cosh B
    rw [centered,zero_mul,add_zero]
  refine (sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (sec a) (nn a))).trans ?_
  rw [sumsec,← Bsq]
  exact cosh_le_exp_half_sq B

variable {V : Type*} [Fintype V]

def markProductMass (μ : V → Ω → ℝ) (bits : V → Ω) : ℝ := ∏ v, μ v (bits v)

theorem markProductMass_total (μ : V → Ω → ℝ) (total : ∀ v, ∑ a, μ v a = 1) :
    (∑ bits : V → Ω, markProductMass μ bits) = 1 := by
  unfold markProductMass
  have eq : (∏ v, ∑ a, μ v a) = ∑ bits : V → Ω, ∏ v, μ v (bits v) := by
    simp only [prod_univ_sum]
    simp
  rw [← eq]
  exact prod_eq_one fun v _ => total v

theorem markProduct_exp_sum (μ f : V → Ω → ℝ) (t : ℝ) :
    markMean (markProductMass μ) (fun bits => exp (t*(∑ v, f v (bits v)))) =
      ∏ v, markMean (μ v) (fun a => exp (t*f v a)) := by
  unfold markMean markProductMass
  simp_rw [mul_sum,exp_sum,← prod_mul_distrib]
  symm
  simp only [prod_univ_sum]
  simp

theorem markProduct_exp_le (μ f : V → Ω → ℝ) (nn : ∀ v a, 0 ≤ μ v a)
    (total : ∀ v, ∑ a, μ v a = 1) (centered : ∀ v, markMean (μ v) (f v) = 0) {A : ℝ} (an : 0 ≤ A)
    (bound : ∀ v a, |f v a| ≤ A) (t : ℝ) :
    markMean (markProductMass μ) (fun bits => exp (t*(∑ v, f v (bits v)))) ≤
      exp (((Fintype.card V:ℝ)*A^2)*t^2/2) := by
  rw [markProduct_exp_sum]
  refine (prod_le_prod₀ (g:=fun _ => exp (A^2*t^2/2))
    (fun v _ => sum_nonneg fun a _ => mul_nonneg (nn v a) (exp_pos _).le)
    (fun v _ => markMean_exp_le (μ v) (f v) (nn v) (total v) (centered v) an (bound v) t)).trans_eq ?_
  rw [prod_const,← exp_natCast_mul,card_univ]
  congr 1
  ring

end Response.Zigzag.Replica.FibreRepair
