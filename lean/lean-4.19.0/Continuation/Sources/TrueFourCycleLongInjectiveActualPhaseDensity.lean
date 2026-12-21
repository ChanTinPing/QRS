module

public import TrueFourCycleLongInjectiveActualPhaseRootBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical Topology
noncomputable section

theorem longInjective_benchmark_sqrt_budget (h : ℝ) (hh : 0<h) :
    0≤degreeGateModelQ h 1 ∧ degreeGateModelQ h 1*Real.sqrt h≤1 := by
  have hP : 0<degreeGateModelQ h 1 := Real.exp_pos _
  have hSq : (degreeGateModelQ h 1)^2=(1+2*h)⁻¹ := by
    unfold degreeGateModelQ
    rw [pow_two,←Real.exp_add,show -(Real.log (1+2*h*1)/2)+
      -(Real.log (1+2*h*1)/2)= -Real.log (1+2*h) by ring,
      Real.exp_neg,Real.exp_log (by positivity)]
  have H : (degreeGateModelQ h 1*Real.sqrt h)^2≤1 := by
    rw [mul_pow,hSq,Real.sq_sqrt hh.le]
    rw [inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨hP.le,?_⟩
  by_contra! hf
  have hV : 0≤degreeGateModelQ h 1*Real.sqrt h := by positivity
  nlinarith [sq_nonneg (degreeGateModelQ h 1*Real.sqrt h-1)]

theorem longInjective_same_cut_phase_amplitude (N i : ℕ) (hn : 12≤N) (hi : i≤sharedBFLH N) :
    let h := sharedBFLD N i
    let d := (N:ℝ)*sharedBFLp N i
    0≤(6*h/d)*degreeGateModelQ h 1 ∧
      (6*h/d)*degreeGateModelQ h 1≤12*(N:ℝ)^(-1/2:ℝ) := by
  intro h d
  have hn₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp := longInjective_density_pos hn hi
  have hD : 0<d := by unfold d; positivity
  have hh : 0<h := by unfold h sharedBFLD; positivity
  have hQ := longInjective_benchmark_sqrt_budget h hh
  have hId : d=Real.sqrt (N:ℝ)*Real.sqrt h := by
    unfold d h sharedBFLD
    rw [Real.sqrt_mul hn₀.le,Real.sqrt_sq_eq_abs,abs_of_pos hp]
    rw [←mul_assoc,←pow_two,Real.sq_sqrt hn₀.le]
  have hS := Real.sqrt_pos.2 hn₀
  have hhS := Real.sqrt_pos.2 hh
  have H : (6*h/d)*degreeGateModelQ h 1=
      (6/Real.sqrt (N:ℝ))*(degreeGateModelQ h 1*Real.sqrt h) := by
    rw [hId]
    field_simp [hS.ne',hhS.ne']
    have ht : (Real.sqrt h)^2=h := Real.sq_sqrt hh.le
    linear_combination -6 * degreeGateModelQ h 1 * Real.sqrt (N:ℝ) * ht
  refine ⟨mul_nonneg (by positivity) hQ.1,?_⟩
  rw [H]
  have H' := mul_le_mul_of_nonneg_left hQ.2 (show 0≤6/Real.sqrt (N:ℝ) by positivity)
  refine H'.trans ?_
  rw [mul_one,Real.sqrt_eq_rpow,show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg hn₀.le]
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr (Real.rpow_nonneg hn₀.le _))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
