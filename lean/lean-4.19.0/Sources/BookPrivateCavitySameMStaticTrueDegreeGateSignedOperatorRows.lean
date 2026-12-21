module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedCoupledFlow
public import Mathlib.Analysis.Normed.Lp.PiLp
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

def degreeGateOperatorEntry (A : (E→ℝ)→L[ℝ] (E→ℝ)) (e j : E) : ℝ :=
  A (Pi.single j 1) e

theorem degree_gate_operator_as_row (A : (E→ℝ)→L[ℝ] (E→ℝ)) (v : E→ℝ) (e : E) :
    A v e=∑ j,degreeGateOperatorEntry A e j*v j := by
  have h (j : E) : (Pi.single j (v j) : E→ℝ)=v j • (Pi.single j (1:ℝ) : E→ℝ) := by
    funext x
    by_cases h : x=j <;> simp [Pi.single_apply,h]
  rw [←Finset.univ_sum_single v, map_sum, Finset.sum_apply]
  conv_rhs => rw [Finset.univ_sum_single v]
  simp only [h,ContinuousLinearMap.map_smul,Pi.smul_apply,smul_eq_mul,degreeGateOperatorEntry,mul_comm]

theorem degree_gate_operator_abs_row (A : (E→ℝ)→L[ℝ] (E→ℝ)) (e : E) :
    ∑ j,|degreeGateOperatorEntry A e j| ≤‖A‖ := by
  let v : E→ℝ := fun j=>if 0≤degreeGateOperatorEntry A e j then 1 else -1
  have hv : ‖v‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j=>by
    simp only [v,Real.norm_eq_abs]
    split_ifs <;> norm_num)
  have ha : A v e=∑ j,|degreeGateOperatorEntry A e j| := by
    rw [degree_gate_operator_as_row]
    apply sum_congr rfl
    intro j _
    unfold v
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have hy : ‖A v‖≤‖A‖ := (A.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  rw [←ha]
  exact (le_abs_self _).trans ((norm_le_pi_norm (A v) e).trans hy)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
