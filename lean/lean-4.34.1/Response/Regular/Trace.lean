module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {I : Type*} [Fintype I]

def pairDet (D : ℝ) (x : I → ℝ) :=
  ∏ i, ∏ j, (1-D*x i*x j)
def cycleRate (D : ℝ) (n : ℕ) := D^(n+1)/(2*((n:ℝ)+1))
def traceExcess (x : I → ℝ) (n : ℕ) := ∑ i, (x i)^(n+1)

/-- Only pairwise products require the convergent logarithmic series.
The argument works for negative individual eigenvalues below -1/D. -/
theorem trace_series (D : ℝ) (x : I → ℝ) (h : ∀ i j, |D*x i*x j| < 1) :
    HasSum (fun n => cycleRate D n * traceExcess x n ^ 2) (-log (pairDet D x)/2) := by
  have pos (i j) : 0 < 1-D*x i*x j := sub_pos.mpr ((le_abs_self _).trans_lt (h i j))
  have row (i : I) :
      HasSum (fun n : ℕ => ∑ j, (D*x i*x j)^(n+1) / ((n:ℝ)+1))
        (∑ j, -log (1-D*x i*x j)) :=
    hasSum_sum (f := fun j (n:ℕ) => (D*x i*x j)^(n+1)/((n:ℝ)+1))
      (fun j _ => hasSum_pow_div_log_of_abs_lt_one (h i j))
  have total := (hasSum_sum (s:=Finset.univ)
    (f:=fun i (n:ℕ) => ∑ j, (D*x i*x j)^(n+1)/((n:ℝ)+1))
    (fun i _ => row i)).div_const 2
  unfold pairDet
  rw [log_prod (fun i _ => (Finset.prod_pos fun j _ => pos i j).ne')]
  simp_rw [log_prod (fun j _ => (pos _ j).ne')]
  simp only [Finset.sum_neg_distrib] at total
  refine total.congr_fun fun n => ?_
  unfold cycleRate traceExcess
  simp only [mul_pow,div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum]
  field_simp

/-- Cancellation of the two one-replica determinant factors. -/
theorem determinant_ratio (D : ℝ) (x : I → ℝ) (h : ∀ i j, |D*x i*x j| < 1)
    {P : ℝ} (hp : 0 < P) :
    (√(P^2 * pairDet D x))⁻¹ / ((√P)⁻¹)^2 =
      exp (-log (pairDet D x)/2) := by
  have pos : 0 < pairDet D x := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
    sub_pos.mpr ((le_abs_self _).trans_lt (h i j))
  rw [neg_div,exp_neg,exp_half,exp_log pos, sqrt_mul (sq_nonneg _),sqrt_sq hp.le,
    inv_pow,sq_sqrt hp.le]
  field_simp


def simpleExponent (D : ℝ) (x : I → ℝ) (b : ℕ → ℝ) (A B : ℝ) :=
  -log (pairDet D x)/2 - B + 2*A -
    ∑ i ∈ Finset.range 2, cycleRate D i * (traceExcess x i-b i)^2

theorem remaining_series (D : ℝ) (x : I → ℝ) (h : ∀ i j, |D*x i*x j| < 1)
    (b : ℕ → ℝ) {A B : ℝ} (ha : HasSum (fun i => cycleRate D i * b i) A)
    (hb : HasSum (fun i => cycleRate D i * (2*(1+traceExcess x i)*b i-b i^2)) B) :
    HasSum (fun j => cycleRate D (j+2) * ((1+traceExcess x (j+2)-b (j+2))-1)^2)
      (simpleExponent D x b A B) := by
  have all : HasSum (fun i => cycleRate D i*(traceExcess x i-b i)^2)
      (-log (pairDet D x)/2 - B + 2*A) := by
    refine (((trace_series D x h).sub hb).add (ha.mul_left 2)).congr_fun ?_
    intro i
    ring
  exact ((hasSum_nat_add_iff' 2).mpr all).congr_fun fun j => by ring

theorem simple_ratio (D : ℝ) (x : I → ℝ) (h : ∀ i j, |D*x i*x j| < 1)
    {P : ℝ} (hp : 0 < P) (b : ℕ → ℝ) (A B : ℝ) :
    let u := fun j => 1 + traceExcess x j - b j
    let S := Finset.range 2
    let p₀ := exp (-(∑ j ∈ S, cycleRate D j))
    let c₁ := (√P)⁻¹ * exp (-A) * exp (-(∑ j ∈ S, cycleRate D j*u j))
    let c₂ := (√(P^2*pairDet D x))⁻¹ * exp (-B) * exp (-(∑ j ∈ S, cycleRate D j*u j^2))
    c₂*p₀/c₁^2 = exp (simpleExponent D x b A B) := by
  intro u S p₀ c₁ c₂
  let a := ∑ j ∈ S, cycleRate D j
  let a₁ := ∑ j ∈ S, cycleRate D j*u j
  let a₂ := ∑ j ∈ S, cycleRate D j*u j^2
  have eq : (∑ i ∈ Finset.range 2, cycleRate D i * (traceExcess x i-b i)^2) =
      a₂ - 2*a₁ + a := by
    unfold a₂ a₁ a u S
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold simpleExponent
  rw [eq, show -log (pairDet D x)/2 - B + 2*A - (a₂-2*a₁+a) =
        -log (pairDet D x)/2 + (-B) + (-a₂) + (-a) - ((-A)+(-A)) - ((-a₁)+(-a₁)) by ring]
  rw [exp_sub,exp_sub,exp_add,exp_add,exp_add,exp_add,exp_add,← determinant_ratio D x h hp]
  change ((√(P^2*pairDet D x))⁻¹ * exp (-B) * exp (-a₂)) * exp (-a) /
    ((√P)⁻¹ * exp (-A) * exp (-a₁))^2 = _
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Response.Regular
