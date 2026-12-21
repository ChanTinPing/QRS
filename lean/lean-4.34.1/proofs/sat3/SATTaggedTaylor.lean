module

public import Response.SATSign.FaceHighBlueGain
@[expose] public section

/-!
# A second-difference replacement for the inverse-survival price

For n additional iid marks a bounded upper second difference controls
the final first difference by the average increment. Poisson shifting
then pays exactly E[N(N-1)]/2, with no derivative of a measure.
-/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory
open Response.ER (poissonMass mass_total mass_mean mass_nonneg)

theorem discrete_taylor {F : ℕ → ℝ} {C : ℝ}
    (h : ∀ n, F (n+2) - 2*F (n+1) + F n ≤ C) (n : ℕ) :
    ((n:ℝ)+1)*(F (n+1)-F n-(n:ℝ)*C/2) ≤ F (n+1)-F 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    have ht := mul_le_mul_of_nonneg_left (h n) (by positivity : 0 ≤ (n:ℝ)+1)
    linarith only [ih,ht]

theorem poisson_taylor {F : ℕ → ℝ} {C r U V : ℝ} (hr : 0 ≤ r)
    (h : ∀ n, F (n+2) - 2*F (n+1) + F n ≤ C)
    (hF : HasSum (fun n => poissonMass r n * F n) U)
    (hG : HasSum (fun n => poissonMass r n * (F (n+1)-F n)) V) :
    r * V - r^2*C/2 ≤ U - F 0 := by
  have h1 := (hG.sub ((mass_mean hr).mul_right (C/2))).mul_left r
  have h2 := (hasSum_nat_add_iff' 1).mpr (hF.sub ((mass_total hr).mul_right (F 0)))
  simp only [Finset.sum_range_one,sub_self,one_mul,sub_zero] at h2
  rw [show r*V-r^2*C/2 = r*(V-r*(C/2)) by ring]
  refine hasSum_le ?_ h1 h2
  intro n
  have he : r * poissonMass r n = poissonMass r (n+1) * ((n:ℝ)+1) := by
    simp only [poissonMass,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
  have hi := mul_le_mul_of_nonneg_left (discrete_taylor h n) (mass_nonneg hr (n+1))
  rw [show r*(poissonMass r n*(F (n+1)-F n)-poissonMass r n*(n:ℝ)*(C/2)) =
      (r * poissonMass r n)*(F (n+1)-F n-(n:ℝ)*C/2) by ring,he]
  linarith only [hi]

#print axioms poisson_taylor
end Response.SATSign.Tagged
