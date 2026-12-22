module

public import TrueFourCycleEffectiveSignedResourceProxyLocalOmitted
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped Interval
noncomputable section

/-- Local auxiliary envelope without any footprint sum. The history
forcing is integrated on the same closed stopped interval. -/
theorem effective_proxy_local_aux_from_history {J : Type*} [Fintype J]
    (g gd : ℝ→J→ℝ) (X Y : ℝ→ℝ) {S A f : ℝ} (hf : 0≤f)
    (hg : ContinuousOn g (Icc 0 S)) (hg0 : g 0=0)
    (hX : ContinuousOn X (Icc 0 S)) (hY : ContinuousOn Y (Icc 0 S))
    (hX₀ : ∀ t∈Icc 0 S,0≤X t) (hY₀ : ∀ t∈Icc 0 S,0≤Y t)
    (hgd : ∀ j,ContinuousOn (fun t=>gd t j) (Icc 0 S))
    (hDg : ∀ t∈Ioo 0 S,∀ j,HasDerivAt (fun u=>g u j) (gd t j) t)
    (hRg : ∀ t∈Icc 0 S,∀ j,|gd t j|≤f*(X t+Y t))
    (hYcap : ∀ t∈Icc 0 S,Y t≤A*Real.exp (3*t)+4*‖g t‖) :
    ∀ t∈Icc 0 S,Y t≤A*Real.exp (3*t)+(4*f)*∫ v in (0:ℝ)..t,X v+Y v := by
  have H := effective_proxy_norm_le_integrated_rows g gd (fun t=>f*(X t+Y t))
    hg hg0 hgd (continuousOn_const.mul (hX.add hY))
    (fun t ht=>mul_nonneg hf (add_nonneg (hX₀ t ht) (hY₀ t ht))) hDg hRg
  intro t ht
  refine (hYcap t ht).trans (add_le_add_right (mul_le_mul_of_nonneg_left (H t ht) (by norm_num)) _ |>.trans_eq ?_)
  rw [intervalIntegral.integral_const_mul]
  ring

#print axioms effective_proxy_local_aux_from_history
end
end JSP960.TrueFourCycle
