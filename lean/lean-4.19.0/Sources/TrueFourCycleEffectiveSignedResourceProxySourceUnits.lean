module

public import TrueFourCycleEffectiveSignedResourceProxyMixedTime
public import TrueFourCycleEffectiveLinkTimeRecovered
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Interval BigOperators
noncomputable section

theorem effective_proxy_phase_square (u : ℝ) :
    Real.exp (2*u)*(Real.exp (-u))^2=1 := by
  rw [sq,←Real.exp_add,←Real.exp_add,show 2*u+(-u+ -u)=0 by ring,Real.exp_zero]

/-- Converts the per-row absolute source bound in physical probability
units to the literal derivative of the normalized root. -/
theorem effective_proxy_local_source_row {T : Type*} (S : Finset T) (Θ : T→ℝ)
    {D m u V : ℝ} (hD : 0<D) (hm : Real.exp (-u)/2≤ m)
    (hΘ : (∑ q∈S,|Θ q|)/(D*(Real.exp (-u))^3)≤V) :
    |∑ q∈S,(Real.exp (2*u)/D)*(Θ q/m)|≤2*V := by
  let Q := Real.exp (-u)
  have hQ : 0<Q := Real.exp_pos _
  have hm' : 0 < m := (by positivity : 0<Q/2) |>.trans_le hm
  have hc : 0≤Real.exp (2*u)/D := by positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg hc,abs_div,abs_of_pos hm',←Finset.mul_sum,←Finset.sum_div]
  have H : (Real.exp (2*u)/D)*((∑ q∈S,|Θ q|)/m) =
      Q/m*((∑ q∈S,|Θ q|)/(D*Q^3)) := by
    field_simp [hQ.ne',hD.ne',hm'.ne']
    have H := effective_proxy_phase_square u
    change Real.exp (2*u)*Q^2=1 at H
    calc
      _ = (Real.exp (2*u)*Q^2)*(Q*(∑ q∈S,|Θ q|))*(D*m) := by ring
      _ = _ := by rw [H,one_mul]
  rw [H]
  have hQm : Q/m≤2 := (div_le_iff₀ hm').mpr (by linarith)
  exact mul_le_mul hQm hΘ (by positivity) (by norm_num)

theorem effective_proxy_local_source_history {D m u V W P K : ℝ}
    (hu : 0≤u) (hD : 0<D) (hW : 0≤W)
    (hm : Real.exp (-u)/2≤ m)
    (hP : |P|/Real.exp (-u)≤V*Real.exp (3*u))
    (hK : |K|≤effectiveLinkPhysicalTime D u*W) :
    2*(|P|/m)+4*|K|≤(4*V+2*W/D)*Real.exp (3*u) := by
  let Q := Real.exp (-u)
  have hQ : 0<Q := Real.exp_pos _
  have hm' : 0 < m := (by positivity : 0<Q/2) |>.trans_le hm
  have hP' : |P|/m≤2*(V*Real.exp (3*u)) := by
    have H : |P|/m=(Q/m)*(|P|/Q) := by field_simp [hm'.ne',hQ.ne']; ring
    rw [H]
    exact mul_le_mul ((div_le_iff₀ hm').mpr (by linarith)) hP (by positivity) (by norm_num)
  have ht : effectiveLinkPhysicalTime D u≤Real.exp (3*u)/(2*D) := by
    unfold effectiveLinkPhysicalTime
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [Real.exp_le_exp.mpr (show 2*u≤3*u by linarith)]
  have hK' := hK.trans (mul_le_mul_of_nonneg_right ht hW)
  have hK'' : Real.exp (3*u)/(2*D)*W = (W/D)*Real.exp (3*u)/2 := by ring
  rw [hK''] at hK'
  linarith only [hK',hP',show (4*V+2*W/D)*Real.exp (3*u)=4*(V*Real.exp (3*u))+2*((W/D)*Real.exp (3*u)) by ring]

#print axioms effective_proxy_local_source_row
#print axioms effective_proxy_local_source_history
end
end JSP960.TrueFourCycle
