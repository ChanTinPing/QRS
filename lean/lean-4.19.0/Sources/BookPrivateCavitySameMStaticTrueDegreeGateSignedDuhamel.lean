module

public import BookJointSurvivalCavityInterior
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set NormedSpace intervalIntegral
open JSP960.BookJointSurvival
open scoped Classical Interval BigOperators
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem degree_gate_signed_duhamel_residual
    (A : V→L[ℝ] V) (z g F E : ℝ→V) (S P ε : ℝ)
    (hS : 0≤S) (hP : 0≤P) (_hε : 0≤ε)
    (hCz : ContinuousOn z (Icc 0 S)) (hCg : ContinuousOn g (Icc 0 S))
    (hE : ContinuousOn E (Icc 0 S))
    (h0 : z 0=g 0)
    (hz : ∀ s∈Ioo 0 S,HasDerivAt z (A (z s)+F s+E s) s)
    (hg : ∀ s∈Ioo 0 S,HasDerivAt g (A (g s)+F s) s)
    (hOp : ∀ s∈Icc 0 S,‖exp (s • A)‖≤P)
    (hErr : ∀ s∈Icc 0 S,‖E s‖≤ε) :
    ‖z S-g S‖≤P*S*ε := by
  let v := fun s=>z s-g s
  have hD (s : ℝ) (hs : s∈Ioo 0 S) : HasDerivAt v (A (v s)+E s) s := by
    convert (hz s hs).sub (hg s hs) using 1
    simp only [v,ContinuousLinearMap.map_sub]
    abel
  have hExp : Continuous (fun x : ℝ=>exp ((S-x) • A)) :=
    by
    have hCont : Continuous (exp : (V →L[ℝ] V) → (V →L[ℝ] V)) :=
      continuous_iff_continuousAt.mpr (fun a => (exp_analytic (𝕂 := ℝ) a).continuousAt)
    exact hCont.comp ((continuous_const.sub continuous_id).smul continuous_const)
  have hCS : ContinuousOn (fun s=>(exp ((S-s) • A)) (E s)) (Icc 0 S) := hExp.continuousOn.clm_apply hE
  have hV := vector_duhamel_identity_interior A v E S hS (hCz.sub hCg) hD
    (hCS.intervalIntegrable_of_Icc hS)
  change z S-g S = _ at hV
  rw [show v 0=0 by simp [v,h0],map_zero,zero_add] at hV
  rw [hV]
  have hPoint (s : ℝ) (hs : s∈Icc 0 S) : ‖(exp ((S-s) • A)) (E s)‖≤P*ε := by
    refine ((exp ((S-s) • A)).le_opNorm (E s)).trans ?_
    apply mul_le_mul (hOp _ ⟨by linarith [hs.2],by linarith [hs.1]⟩) (hErr s hs) (norm_nonneg _) hP
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun s=>(exp ((S-s) • A)) (E s))
    (a:=0) (b:=S) (C:=P*ε) (fun x hx=>hPoint x (by simpa only [uIcc_of_le hS] using uIoc_subset_uIcc hx))
  rw [sub_zero,abs_of_nonneg hS] at h
  exact h.trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
