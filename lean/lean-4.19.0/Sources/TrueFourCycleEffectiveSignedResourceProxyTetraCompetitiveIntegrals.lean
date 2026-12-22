module

public import TrueFourCycleEffectiveSignedResourceProxyTetraTimeBills
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
open scoped Interval
noncomputable section

/-- Per-competitor loss under any conditioning on queried seed edges.
The conditional seed factor is at most one; only the shared exterior
spoke is charged. No factorization of the two competitors is used. -/
theorem effective_proxy_tetra_competitor_upper {D u : ℝ} (hD : 0<D) (hu : 0≤u)
    (M R Qc : ℝ→ℝ) (hMc : Continuous M) (hRc : Continuous R) (hQc : Continuous Qc)
    (hM : ∀ x∈Icc 0 (effectiveLinkPhysicalTime D u),0≤M x ∧ M x≤4*effectiveProxySafeProfile D x^2)
    (hR : ∀ x∈Icc 0 (effectiveLinkPhysicalTime D u),0≤R x ∧ R x≤1)
    (hQ : ∀ x∈Icc 0 (effectiveLinkPhysicalTime D u),0≤Qc x ∧ Qc x≤2*effectiveProxySafeProfile D x) :
    (∫ x in (0:ℝ)..effectiveLinkPhysicalTime D u,M x*(∫ y in (0:ℝ)..x,R y*Qc y))≤
      8*(Real.exp u-1-u)/D^2 := by
  let t := effectiveLinkPhysicalTime D u
  let Q := effectiveProxySafeProfile D
  have ht : 0≤t := by
    unfold t effectiveLinkPhysicalTime
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
  have hQe : Continuous Q := effective_proxy_safe_profile_cont hD
  have hC (f : ℝ→ℝ) (hf : Continuous f) : Continuous (fun a=>∫ s in (0:ℝ)..a,f s) :=
    effective_proxy_mixed_source_continuous (I:=Unit) (T:=Unit) (fun _ s _ _=>f s) () () (hf.comp continuous_snd)
  calc
    _ ≤ ∫ x in (0:ℝ)..t,8*(Q x^2*(∫ y in (0:ℝ)..x,Q y)) := by
      apply intervalIntegral.integral_mono_on ht
      · exact (hMc.mul (hC _ (hRc.mul hQc))).intervalIntegrable _ _
      · exact (continuous_const.mul ((hQe.pow 2).mul (hC _ hQe))).intervalIntegrable _ _
      · intro x hx
        have hX : Icc (0:ℝ) x⊆Icc 0 t := fun _ hy=>⟨hy.1,hy.2.trans hx.2⟩
        have hn : 0≤∫ y in (0:ℝ)..x,R y*Qc y :=
          intervalIntegral.integral_nonneg hx.1 (fun y hy=>mul_nonneg (hR y (hX hy)).1 (hQ y (hX hy)).1)
        have H : (∫ y in (0:ℝ)..x, R y * Qc y) ≤ ∫ y in (0:ℝ)..x, 2 * Q y :=
          intervalIntegral.integral_mono_on hx.1 ((hRc.mul hQc).intervalIntegrable 0 x)
            ((continuous_const.mul hQe).intervalIntegrable 0 x)
            (fun y hy => (mul_le_of_le_one_left (hQ y (hX hy)).1 (hR y (hX hy)).2).trans (hQ y (hX hy)).2)
        rw [intervalIntegral.integral_const_mul] at H
        exact (mul_le_mul (hM x hx).2 H hn (by positivity)).trans_eq (by ring)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,effective_proxy_tetra_one_competitor_time hD hu]
      ring

#print axioms effective_proxy_tetra_competitor_upper
end
end JSP960.TrueFourCycle
