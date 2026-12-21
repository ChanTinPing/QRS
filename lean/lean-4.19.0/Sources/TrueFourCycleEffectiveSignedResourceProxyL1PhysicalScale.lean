module

public import TrueFourCycleEffectiveSignedResourceProxyL1Charted
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

/-- The factor exp(u) in (20) cancels exactly on returning to
unscaled physical probability units. -/
theorem effective_proxy_l1_physical_scale {E : Type*} [Fintype E]
    (r m z : E→ℝ) {u B : ℝ} (hm : ∀ e,0 < m e ∧ m e≤(5/4)*Real.exp (-u))
    (hz : ∀ e,z e=r e/m e-1)
    (hB : (∑ e,|z e|)≤B*Real.exp u) :
    (∑ e,|r e-m e|)≤(5/4)*B := by
  have H (e : E) (_ : e∈(univ:Finset E)) : |r e-m e|≤((5/4)*Real.exp (-u))*|z e| := by
    have Hd : r e-m e=m e*z e := by rw [hz e]; field_simp [(hm e).1.ne']
    rw [Hd,abs_mul,abs_of_pos (hm e).1]
    exact mul_le_mul_of_nonneg_right (hm e).2 (abs_nonneg _)
  refine (sum_le_sum H).trans ?_
  rw [←mul_sum]
  have H := mul_le_mul_of_nonneg_left hB (show 0≤(5/4)*Real.exp (-u) by positivity)
  refine H.trans_eq ?_
  have he : Real.exp (-u)*Real.exp u=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  calc
    _ = (5/4)*B*(Real.exp (-u)*Real.exp u) := by ring
    _ = _ := by rw [he,mul_one]

#print axioms effective_proxy_l1_physical_scale
end
end JSP960.TrueFourCycle
