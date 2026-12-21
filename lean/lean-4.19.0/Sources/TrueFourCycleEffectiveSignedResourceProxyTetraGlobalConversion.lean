module

public import TrueFourCycleEffectiveSignedResourceProxyTetraWinnerSharp
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section

/-- The six-life sharp phase estimate has enough decay for the full
tetra roster `O(n D³)` in the equal-time and terminal mixed budget.
The mixed neutral factor is at most one; it need not already agree with
the private marginal for this absolute estimate. -/
theorem effective_proxy_tetra_global_conversion
    {F : Type*} (R : Finset F)
    {D A u v : ℝ} (hD : 0<D) (hv : 0≤v)
    (hR : (R.card:ℝ)≤A*D^3) (Ψ C M : F→ℝ)
    (hΨ : ∀ x∈R,|Ψ x|≤(1792/D^2)*Real.exp (-u)*(Real.exp (-v))^2*Real.exp u)
    (hC : ∀ x∈R,|C x|≤(512/D^2)*Real.exp (-v))
    (hM : ∀ x∈R,|M x|≤1) :
    (∑ x∈R, (|Ψ x|+|M x*C x|))≤
      2304*A*D*Real.exp (-u)*(Real.exp (-v))^2*Real.exp (u+v) := by
  have hU := Real.exp_pos (-u)
  have hV := Real.exp_pos (-v)
  have hU' : Real.exp (-u)*Real.exp u=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hV' : Real.exp v*Real.exp (-v)=1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hvV : Real.exp (-v)≤1 := by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hΨ' (x : F) (hx : x∈R) : |Ψ x|≤(1792/D^2)*Real.exp (-v) := by
    have H := mul_le_mul_of_nonneg_left hvV (show 0≤(1792/D^2)*Real.exp (-v) by positivity)
    exact (hΨ x hx).trans ((show (1792/D^2)*Real.exp (-u)*(Real.exp (-v))^2*Real.exp u
        = ((1792/D^2)*Real.exp (-v)*Real.exp (-v))*(Real.exp (-u)*Real.exp u) by ring).le.trans
      (by rw [hU',mul_one]; simpa using H))
  have hC' (x : F) (hx : x∈R) : |M x*C x|≤(512/D^2)*Real.exp (-v) := by
    rw [abs_mul]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (hM x hx))).trans (hC x hx)
  calc
    _ ≤ ∑ _x∈R,(2304/D^2)*Real.exp (-v) := Finset.sum_le_sum (fun x hx=>
      (add_le_add (hΨ' x hx) (hC' x hx)).trans_eq (by ring))
    _ = (R.card:ℝ)*((2304/D^2)*Real.exp (-v)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (A*D^3)*((2304/D^2)*Real.exp (-v)) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := by
      rw [Real.exp_add]
      calc
        _ = 2304*A*D*Real.exp (-v) := by field_simp [hD.ne']; ring
        _ = (2304*A*D*Real.exp (-v))*(Real.exp (-u)*Real.exp u)*(Real.exp v*Real.exp (-v)) := by rw [hU',hV',mul_one,mul_one]
        _ = _ := by ring

#print axioms effective_proxy_tetra_global_conversion
end
end JSP960.TrueFourCycle

