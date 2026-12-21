module

public import TrueFourCycleEffectiveSignedResourceProxyTetraTimeBills
@[expose] public section

namespace JSP960.TrueFourCycle
open Set
noncomputable section

theorem effective_tetra_port_band_of_relative
    {m p q δ : ℝ} (hq : 0 < q) (hδ : δ ≤ 1/4)
    (hm : q/2 ≤ m ∧ m ≤ (5/4)*q) (hp : |p/m-1| ≤ δ) :
    0 < p ∧ p ≤ 2*q := by
  have hm0 : 0 < m := (by linarith : 0 < q/2).trans_le hm.1
  have hp0 := abs_le.mp hp
  have hL : (3/4:ℝ)*m ≤ p := (le_div_iff₀ hm0).mp (by linarith only [hp0.1,hδ])
  have hU : p ≤ (5/4:ℝ)*m := (div_le_iff₀ hm0).mp (by linarith only [hp0.2,hδ])
  refine ⟨(mul_pos (by norm_num) hm0).trans_le hL, hU.trans ?_⟩
  have H := mul_le_mul_of_nonneg_left hm.2 (show 0 ≤ (5/4:ℝ) by norm_num)
  nlinarith only [H,hq]

#print axioms effective_tetra_port_band_of_relative
end
end JSP960.TrueFourCycle

