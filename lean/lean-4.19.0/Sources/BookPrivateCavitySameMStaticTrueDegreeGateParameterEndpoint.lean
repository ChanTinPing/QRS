module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterJet
public import Mathlib.Analysis.Calculus.FDeriv.Extend
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Set
open scoped Topology
noncomputable section

theorem degree_gate_deriv_at_closed_window (f g : ℝ→ℝ) (a : ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hD : ∀ b∈Ioo (0:ℝ) 1,HasDerivAt f (g b) b) :
    HasDerivWithinAt f (g a) (Icc (0:ℝ) 1) a := by
  have h₀ : 𝓝[Ioo (0:ℝ) 1] a ≤ 𝓝 a := nhdsWithin_le_nhds
  have hJ : Tendsto (fun x=>g x • (ContinuousLinearMap.id ℝ ℝ)) (𝓝[Ioo (0:ℝ) 1] a)
      (𝓝 (g a • (ContinuousLinearMap.id ℝ ℝ))) :=
    ((hg.tendsto a).mono_left h₀).smul tendsto_const_nhds
  have hE : (fun x=>g x • (ContinuousLinearMap.id ℝ ℝ)) =ᶠ[𝓝[Ioo (0:ℝ) 1] a] fderiv ℝ f := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    have h := (hD b hb).hasFDerivAt.fderiv
    rw [h]
    apply ContinuousLinearMap.ext
    intro x
    simp [mul_comm]
  have H := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun b hb=>(hD b hb).differentiableAt.differentiableWithinAt) (convex_Ioo (0:ℝ) 1) isOpen_Ioo
    (fun b _=>hf.continuousAt.continuousWithinAt) (hJ.congr' hE)
  rw [closure_Ioo (by norm_num : (0:ℝ)≠1)] at H
  simpa using H.hasDerivWithinAt

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
