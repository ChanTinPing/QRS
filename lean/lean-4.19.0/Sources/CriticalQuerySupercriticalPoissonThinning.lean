module

public import CriticalQuerySupercriticalFilterBinomialExplicit
public import CriticalQueryActualLateNativeReferenceForestAtomPGWPoissonMean
@[expose] public section

/-! Exact scalar thinning, separately from reading a graph FIFO. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

theorem native_poisson_split_factor (μ x : ℝ) (a b : ℕ) :
    Poisson.mass μ (a+b)*forestBinomialMass (a+b) x a=
      Poisson.mass (μ*x) a*Poisson.mass (μ*(1-x)) b := by
  have h0 : ((a+b).choose a:ℝ)*a.factorial*b.factorial=((a+b).factorial:ℝ) := by
    exact_mod_cast (by
      simpa only [Nat.add_sub_cancel_left] using
        (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)))
  have ha : (a.factorial:ℝ)≠0 := by positivity
  have hb : (b.factorial:ℝ)≠0 := by positivity
  have hn : ((a+b).factorial:ℝ)≠0 := by positivity
  unfold forestBinomialMass Poisson.mass
  simp only [Nat.add_sub_cancel_left,pow_add,mul_pow]
  have hExp : Real.exp (-(μ*x))*Real.exp (-(μ*(1-x)))=Real.exp (-μ) := by
    rw [←Real.exp_add,show -(μ*x)+ -(μ*(1-x))= -μ by ring]
  calc
    _ = Real.exp (-μ) * (μ^a*μ^b*x^a*(1-x)^b) / ((a.factorial:ℝ)*b.factorial) := by
      field_simp
      linear_combination (Real.exp (-μ)*μ^a*μ^b*x^a*(1-x)^b)*h0
    _ = _ := by rw [←hExp]; ring

theorem native_poisson_thinning_one_mass (μ x : ℝ) (a : ℕ) :
    HasSum (fun b : ℕ=>Poisson.mass μ (a+b)*forestBinomialMass (a+b) x a)
      (Poisson.mass (μ*x) a) := by
  have h := (Poisson.hasSum_mass (μ*(1-x))).mul_left (Poisson.mass (μ*x) a)
  simp only [mul_one] at h
  simpa only [native_poisson_split_factor] using h

theorem native_poisson_thinning_zero_below_count (μ x : ℝ) (a : ℕ) :
    HasSum (fun n : ℕ=>Poisson.mass μ n*forestBinomialMass n x a) (Poisson.mass (μ*x) a) := by
  have h := native_poisson_thinning_one_mass μ x a
  have hHead : ∑ n∈range a,Poisson.mass μ n*forestBinomialMass n x a=0 := by
    apply sum_eq_zero
    intro n hn
    simp [forestBinomialMass,Nat.choose_eq_zero_of_lt (mem_range.mp hn)]
  apply (hasSum_nat_add_iff' a).mp
  rw [hHead,sub_zero]
  simpa only [Nat.add_comm] using h

def nativePoissonChildTail (μ : ℝ) (d : ℕ) : ℝ :=
  1-∑ j∈range d,Poisson.mass μ j

theorem native_poisson_thinning_acceptance (μ x : ℝ) (d : ℕ) :
    HasSum (fun n : ℕ=>Poisson.mass μ n*(1-∑ j∈range d,forestBinomialMass n x j))
      (nativePoissonChildTail (μ*x) d) := by
  have hAux (S : Finset ℕ) : HasSum (fun n : ℕ=>∑ j∈S,Poisson.mass μ n*forestBinomialMass n x j)
      (∑ j∈S,Poisson.mass (μ*x) j) := by
    induction S using Finset.induction_on with
    | empty => simpa only [sum_empty] using (hasSum_zero : HasSum (fun _ : ℕ=>(0:ℝ)) 0)
    | @insert j S hj ih =>
      simp only [sum_insert hj]
      exact (native_poisson_thinning_zero_below_count μ x j).add ih
  have h := hAux (range d)
  have h' := (Poisson.hasSum_mass μ).sub h
  unfold nativePoissonChildTail
  convert h' using 1
  funext n
  rw [mul_sub,←mul_sum,mul_one]

#print axioms native_poisson_thinning_acceptance
end
end JSP960.CriticalQuery.FixedSample

