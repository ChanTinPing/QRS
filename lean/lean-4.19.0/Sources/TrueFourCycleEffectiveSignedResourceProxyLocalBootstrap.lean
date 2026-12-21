module

public import TrueFourCycleEffectiveSignedResourceProxyLocalFTC
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped Interval
noncomputable section

/-- Close both stopped sup envelopes from exact phase derivatives. The
history derivative sees the sum of root and omitted-root errors. -/
theorem effective_proxy_local_bootstrap {I J : Type*} [Fintype I] [Fintype J]
    (z : ℝ→I→ℝ) (g : ℝ→J→ℝ) (zd : ℝ→I→ℝ) (gd : ℝ→J→ℝ) (Y : ℝ→ℝ)
    {S c e f A B : ℝ} (hS : 0≤S) (hc : 0≤c) (he : 0≤e) (hf : 0≤f)
    (hB : 0≤B) (he₁ : e≤1) (hce : c*e≤1/4)
    (hz : Continuous z) (hg : Continuous g) (hY : Continuous Y) (hz0 : z 0=0) (hg0 : g 0=0)
    (hzd : ∀ i,ContinuousOn (fun u=>zd u i) (Icc 0 S))
    (hgd : ∀ j,ContinuousOn (fun u=>gd u j) (Icc 0 S))
    (hYp : ∀ u∈Icc 0 S,0≤Y u)
    (hDz : ∀ u∈Ioo 0 S,∀ i,HasDerivAt (fun t=>z t i) (zd u i) u)
    (hDg : ∀ u∈Ioo 0 S,∀ j,HasDerivAt (fun t=>g t j) (gd u j) u)
    (hRz : ∀ u∈Icc 0 S,∀ i,|zd u i|≤B*Real.exp (3*u)+c*Y u+(5/2)*‖z u‖)
    (hRg : ∀ u∈Icc 0 S,∀ j,|gd u j|≤f*(‖z u‖+Y u))
    (hAux : ∀ u∈Icc 0 S,Y u≤A*Real.exp (3*u)+e*∫ v in (0:ℝ)..u,‖z v‖+Y v) :
    ∀ u∈Icc 0 S, let K := B+2*c*A
      ‖z u‖≤4*K*Real.exp (3*u) ∧
      Y u≤(2*A+(8*e/3)*K)*Real.exp (3*u) ∧
      ‖g u‖≤(f/3)*(4*K+(2*A+(8*e/3)*K))*Real.exp (3*u) := by
  have hm := effective_proxy_norm_le_integrated_rows z zd
    (fun u=>B*Real.exp (3*u)+c*Y u+(5/2)*‖z u‖)
    hz.continuousOn hz0 hzd (by fun_prop) (fun u hu=>by have HY := hYp u hu; positivity) hDz hRz
  have h := effective_proxy_stopped_margin hS hc he hB he₁ hce hz.norm hY
    (fun _ _=>norm_nonneg _) hYp hm hAux
  intro u hu
  refine ⟨(h u hu).1,(h u hu).2,?_⟩
  have hG := effective_proxy_norm_le_integrated_rows g gd (fun v=>f*(‖z v‖+Y v))
    hg.continuousOn hg0 hgd (by fun_prop) (fun u hu=>by have HY := hYp u hu; positivity) hDg hRg
  have hA : 0≤A := by
    have H := hAux 0 ⟨le_rfl,hS⟩
    simp at H
    exact (hYp 0 ⟨le_rfl,hS⟩).trans H
  let K := B+2*c*A
  have hK : 0≤K := by unfold K; positivity
  have hL : 0≤f*(4*K+(2*A+(8*e/3)*K)) := by positivity
  have hC : Continuous (fun v=>f*(‖z v‖+Y v)) := by fun_prop
  have hh (v : ℝ) (hv : v∈Icc 0 S) :
      f*(‖z v‖+Y v)≤(f*(4*K+(2*A+(8*e/3)*K)))*Real.exp (3*v) := by
    have H := mul_le_mul_of_nonneg_left (add_le_add (h v hv).1 (h v hv).2) hf
    unfold K
    exact H.trans_eq (by ring)
  exact (hG u hu).trans ((effective_proxy_exp3_integral hL hC hh u hu).trans_eq (by ring))

#print axioms effective_proxy_local_bootstrap
end
end JSP960.TrueFourCycle
