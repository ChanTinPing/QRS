module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

/-- The actual q=2 series pays the universal 27^3 and both job factors;
none are concealed in O(1) inside an exponential. -/
theorem higher_off_series_exponent_bound {X d p n C J eta : ℝ}
    (hX : 0≤X) (hd : 0<d) (_hp : 0≤p) (hn : 0≤n)
    (hC : 0≤C ∧ C≤46) (hJ : 0≤J ∧ J≤8) (he : 0≤eta ∧ eta≤1/100)
    (hpD : n*p^2≤2*d) (hLog : Real.log (1+2*d)≤(3/10000000000:ℝ)*X)
    (hexp : Real.exp 1≤3) :
    Real.exp 1*((27:ℝ)^3*n*J*p^2*
      (2*C*J*((1+eta)^2*(Real.log (1+2*d)/(2*d))))) ≤ (27/250:ℝ)*X := by
  obtain ⟨hC0,hC46⟩ := hC
  obtain ⟨hJ0,hJ8⟩ := hJ
  have hA : 0≤Real.log (1+2*d) := Real.log_nonneg (by linarith)
  have hDiv : n*p^2/(2*d)≤1 := (div_le_iff₀ (by positivity)).2 (by simpa using hpD)
  have hDiv₀ : 0≤n*p^2/(2*d) := by positivity
  have hSquare : (1+eta)^2≤(103/100:ℝ) := by nlinarith [mul_nonneg he.1 (sub_nonneg.mpr he.2)]
  calc
    _ = Real.exp 1*((27:ℝ)^3*J*(2*C*J)*(1+eta)^2*
      (n*p^2/(2*d))*Real.log (1+2*d)) := by ring
    _ ≤ (3:ℝ)*(27^3*8*(2*46*8)*(103/100)*1*((3/10000000000:ℝ)*X)) := by
      gcongr
    _ ≤ _ := by nlinarith

/-- On the cap 46, the power prefactor contributes less than one
millionth in the exponent. -/
theorem higher_off_series_beta_bound {X d : ℝ} (C : ℕ)
    (hX : 0≤X) (hd : 0<d) (hC : C≤46)
    (hLog : Real.log (1+2*d)≤(3/10000000000:ℝ)*X) :
    (1+2*d)^(4*C) ≤ Real.exp ((1/1000000:ℝ)*X) := by
  have hC' : (C:ℝ)≤46 := by exact_mod_cast hC
  have hA : 0≤Real.log (1+2*d) := Real.log_nonneg (by linarith)
  rw [← Real.exp_log (by positivity : 0<1+2*d), ← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hC') hA]
end
end JSP960.TrueFourCycle
