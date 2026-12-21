module

public import TrueFourCycleIndependentOffFreshOrdinaryConeAtomFactor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.BookPrivateCavity
open scoped Classical ENNReal BigOperators
noncomputable section

/-- A relative row error no bigger than one half implies an exact
log-ratio with twice the same budget. Only the strictly positive
regular part is divided, never the atom factor 1-a. -/
theorem off_fresh_relative_to_regular_log
    (x q δ : ℝ) (hq : 0<q) (hδ : 0≤δ) (hδ' : δ≤1/2)
    (h : |x-q|≤δ*q) :
    ∃ r : ℝ, x=q*Real.exp r ∧ |r|≤2*δ := by
  have hLo : (1-δ)*q≤x := by linarith only [(abs_le.mp h).1]
  have hHi : x≤(1+δ)*q := by linarith only [(abs_le.mp h).2]
  have hx : 0<x := lt_of_lt_of_le (mul_pos (by linarith) hq) hLo
  have hRatio : 0<x/q := div_pos hx hq
  have hExp : 1+2*δ≤Real.exp (2*δ) := by
    simpa only [add_comm] using Real.add_one_le_exp (2*δ)
  have hSmall : (1:ℝ)≤(1-δ)*(1+2*δ) := by
    nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ')]
  have hExpLo : Real.exp (-(2*δ))≤1-δ := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    exact hSmall.trans (mul_le_mul_of_nonneg_left hExp (by linarith))
  have hU : x/q≤Real.exp (2*δ) :=
    ((div_le_iff₀ hq).mpr hHi).trans (by linarith only [hExp,hδ])
  have hL : Real.exp (-(2*δ))≤x/q :=
    hExpLo.trans ((le_div_iff₀ hq).mpr hLo)
  refine ⟨Real.log (x/q),?_,abs_le.mpr ⟨?_,?_⟩⟩
  · rw [Real.exp_log hRatio]
    field_simp
  · have hh := Real.strictMonoOn_log.monotoneOn
      (show Real.exp (-(2*δ))∈Ioi (0:ℝ) from Real.exp_pos _)
      (show x/q∈Ioi (0:ℝ) from hRatio) hL
    simpa only [Real.log_exp] using hh
  · have hh := Real.strictMonoOn_log.monotoneOn
      (show x/q∈Ioi (0:ℝ) from hRatio)
      (show Real.exp (2*δ)∈Ioi (0:ℝ) from Real.exp_pos _) hU
    simpa only [Real.log_exp] using hh

#print axioms off_fresh_relative_to_regular_log
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
