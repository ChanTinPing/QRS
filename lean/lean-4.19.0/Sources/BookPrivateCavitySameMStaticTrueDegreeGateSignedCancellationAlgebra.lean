module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTaylorLog
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

variable {ι : Type*}

/-- The diagonal log second derivative and the square of first
    derivatives have opposite deterministic leading terms. The explicit
    root gate then pays only the restricted first-derivative error. -/
theorem degree_gate_signed_root_cancel (A : Finset ι) (s q E₁ E₂ E₃ Z : ℝ)
    (u g : ι→ℝ) (hq : 0≤q)
    (hZ : |Z+2*s^2|≤E₁)
    (hu : |(∑ t∈A,(u t)^2)-2*s^2|≤E₂)
    (hg : |∑ t∈A,g t*u t|≤E₃) :
    |q * (Z+(∑ t∈A,(u t)^2)-2*(∑ t∈A,g t*u t))| ≤ q*(E₁+E₂+2*E₃) := by
  rw [abs_mul,abs_of_nonneg hq]
  apply mul_le_mul_of_nonneg_left _ hq
  have H : Z+(∑ t∈A,(u t)^2)-2*(∑ t∈A,g t*u t) =
      (Z+2*s^2)+((∑ t∈A,(u t)^2)-2*s^2)-2*(∑ t∈A,g t*u t) := by ring
  rw [H]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith only [abs_add_le (Z+2*s^2) ((∑ t∈A,(u t)^2)-2*s^2),hZ,hu,hg]

/-- The forcing from one candidate combines the parent contribution
    -4s in gate×incidence with +2s from its child log fields. -/
theorem degree_gate_signed_candidate_force (A : Finset ι) (s E₁ E₂ E₃ : ℝ)
    (x y k : ι→ℝ)
    (hxy : |(∑ t∈A,(x t+y t)^2)-4*s^2|≤E₁)
    (hx : |(∑ t∈A,k t*x t)-2*s|≤E₂)
    (hy : |(∑ t∈A,k t*y t)+4*s|≤E₃) :
    |(∑ t∈A,(2*k t*(x t+y t)-(x t+y t)^2))+4*s+4*s^2|≤E₁+2*E₂+2*E₃ := by
  have hSum : (∑ t∈A,(2*k t*(x t+y t)-(x t+y t)^2)) =
      2*((∑ t∈A,k t*x t)+(∑ t∈A,k t*y t))-(∑ t∈A,(x t+y t)^2) := by
    rw [sum_sub_distrib,←sum_add_distrib,Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro t _
    ring
  rw [hSum]
  have hEq : 2*((∑ t∈A,k t*x t)+(∑ t∈A,k t*y t))-(∑ t∈A,(x t+y t)^2)+4*s+4*s^2 =
    2*(((∑ t∈A,k t*x t)-2*s)+((∑ t∈A,k t*y t)+4*s)) - ((∑ t∈A,(x t+y t)^2)-4*s^2) := by ring
  rw [hEq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith only [abs_add_le ((∑ t∈A,k t*x t)-2*s) ((∑ t∈A,k t*y t)+4*s),hxy,hx,hy]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
