module

public import TrueFourCycleRestoreSameCenter
public import BookPrivateCavitySameMC4Expansion
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookJointSurvival.Timeline
open scoped BigOperators
noncomputable section

/-- A fixed chord axis is counted on all ordered rims; its other axis is its cyclic
    rotate, not its reverse and not an extra factor of eight. -/
theorem restore_two_ordered_diamond_axes {V : Type*} [Fintype V] [DecidableEq V]
    (D : V→V→V→V→ℝ) (q : ℝ) :
    cycleFold (fun a b c d=>q*(D a b c d+D b c d a))=2*q*cycleFold D := by
  have hS (F : V→V→V→V→ℝ) :
      cycleFold (fun a b c d=>q*F a b c d)=q*cycleFold F := by
    simp only [cycleFold,mul_sum]
    refine sum_congr rfl (fun a _=>sum_congr rfl (fun b _=>sum_congr rfl
      (fun c _=>sum_congr rfl (fun d _=>?_))))
    split <;> simp_all only [mul_zero]
  rw [show (fun a b c d=>q*(D a b c d+D b c d a))=
    (fun a b c d=>q*D a b c d+q*D b c d a) by funext a b c d; ring,
    cycleFold_add,hS,hS,cycleFold_rotate D]
  ring

theorem restore_nominal_center_sqrt (n : ℕ) (hn : 0<n) :
    restoreNominalCenter n=1/Real.sqrt (2*(n:ℝ)) := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hS : 0<Real.sqrt (2*(n:ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hProd : Real.sqrt ((n:ℝ)/2)*Real.sqrt (2*(n:ℝ))=n := by
    rw [←Real.sqrt_mul (by positivity)]
    rw [show (n:ℝ)/2*(2*(n:ℝ))=(n:ℝ)^2 by ring,Real.sqrt_sq_eq_abs,abs_of_nonneg hn0.le]
  unfold restoreNominalCenter nativeDegreeScale
  apply (div_eq_div_iff hn0.ne' hS.ne').mpr
  simpa using hProd

theorem restore_cut_nominal_cancellation (n : ℕ) (hn : 12≤n) :
    (t4CutP n)^5*(1/Real.sqrt (2*lowerCommonD n))^5=(restoreNominalCenter n)^5 := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hp := (restore_cut_fraction_bounds n hn).2.1
  have hD : lowerCommonD n=(n:ℝ)*(t4CutP n)^2 := rfl
  rw [←mul_pow,restore_nominal_center_sqrt n (by omega)]
  congr 1
  rw [hD,show 2*((n:ℝ)*(t4CutP n)^2)=(2*(n:ℝ))*(t4CutP n)^2 by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq_eq_abs,abs_of_pos hp]
  field_simp [hp.ne',(Real.sqrt_pos.mpr (show 0<2*(n:ℝ) by positivity)).ne']
  exact mul_comm _ _

theorem restore_ordered_nominal_coefficient (n : ℕ) (hn : 12≤n) :
    2*((n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)*(t4CutP n)^5)*
      ((4/3:ℝ)*(1/Real.sqrt (2*lowerCommonD n))^5) =
    (8/3:ℝ)*restoreOrderedCapacity n (restoreNominalCenter n) := by
  have h := restore_cut_nominal_cancellation n hn
  unfold restoreOrderedCapacity nativeC4DensityCapacity
  linear_combination ((8/3:ℝ)*((n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)))*h

#print axioms restore_two_ordered_diamond_axes
#print axioms restore_ordered_nominal_coefficient
end
end JSP960.TrueFourCycle
