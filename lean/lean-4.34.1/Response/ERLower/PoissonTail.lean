module

public import Response.ER.Quadratic
public import Response.ERLower.PriorWindow
@[expose] public section

/-! A single signed exponential tilt pays either tail of the actual
Poisson degree, including the deterministic validity-floor penalty. -/
open Finset Real Response.ER
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower

theorem poisson_tilt_mass (d r : ℝ) (n : ℕ) :
    poissonMass d n * r^n = exp (d*(r-1)) * poissonMass (d*r) n := by
  unfold poissonMass
  rw [mul_pow]
  have e : exp (d*(r-1)) * exp (-(d*r)) = exp (-d) := by
    rw [← exp_add]
    congr 1
    ring
  rw [← e]
  ring

theorem poisson_tilt_square {d r : ℝ} (hd : 0≤d) (hr : 0≤r) :
    HasSum (fun n => poissonMass d n*r^n*(n:ℝ)^2)
      (exp (d*(r-1)) * (d*r*(d*r+1))) := by
  apply ((mass_square (mul_nonneg hd hr)).mul_left (exp (d*(r-1)))).congr_fun
  intro n
  rw [poisson_tilt_mass,mul_assoc]

theorem poisson_signed_degree_tail {d r : ℝ} (hd : 0≤d) (hr : 0≤r) (θ b : ℝ) :
    (∑' n : ℕ, if b≤θ*(n:ℝ) then poissonMass d n*r^n*(n:ℝ)^2 else 0) ≤
      exp (d*(r*exp θ-1)-b)*(d*(r*exp θ)*(d*(r*exp θ)+1)) := by
  let u : ℕ → ℝ := fun n => if b≤θ*(n:ℝ) then poissonMass d n*r^n*(n:ℝ)^2 else 0
  let v : ℕ → ℝ := fun n => exp (-b)*(poissonMass d n*(r*exp θ)^n*(n:ℝ)^2)
  have hv := (poisson_tilt_square hd (mul_nonneg hr (exp_pos θ).le)).mul_left (exp (-b))
  have hu₀ (n : ℕ) : 0≤u n := by
    have hh := mass_nonneg hd n
    unfold u
    split <;> positivity
  have hu₁ (n : ℕ) : u n≤v n := by
    have hmass := mass_nonneg hd n
    unfold u v
    split
    · rename_i hh
      rw [mul_pow,← exp_natCast_mul]
      have e : exp (-b)*(poissonMass d n*(r^n*exp ((n:ℝ)*θ))*(n:ℝ)^2) =
          (poissonMass d n*r^n*(n:ℝ)^2)*exp ((n:ℝ)*θ-b) := by
        rw [exp_sub,div_eq_mul_inv,← exp_neg]
        ring
      rw [e]
      have hE : 1≤exp ((n:ℝ)*θ-b) := one_le_exp_iff.mpr (by linarith)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hE
        (show 0≤poissonMass d n*r^n*(n:ℝ)^2 by positivity)
    · positivity
  have hm := (Summable.of_nonneg_of_le hu₀ hu₁ hv.summable).tsum_le_tsum hu₁ hv.summable
  rw [hv.tsum_eq] at hm
  rw [sub_eq_add_neg,exp_add]
  convert hm using 1
  ring

end Response.ERLower

#print axioms Response.ERLower.poisson_signed_degree_tail
