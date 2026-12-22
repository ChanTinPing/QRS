module

public import TrueFourCycleEffectiveSignedResourceProxyPathOpenSpokeKernel
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset intervalIntegral JSP960.BookPrivateCavity
open scoped BigOperators Interval Classical
noncomputable section

theorem effective_proxy_left_step_unit {L p : ℕ} (hp : p≤L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    (i : Fin p) (u : ℝ) :
    0≤effectiveSpokeLeftStep hp ν i u ∧ effectiveSpokeLeftStep hp ν i u≤1 := by
  have A := effective_lifetime_tail_bounds (ν (.inl (i.castLE hp).succ)) u
  have B := effective_lifetime_tail_bounds (ν (.inr (i.castLE hp))) u
  exact ⟨mul_nonneg A.1 B.1,((mul_le_of_le_one_left B.1 A.2).trans B.2)⟩

theorem effective_proxy_right_step_unit {L q : ℕ} (hq : q≤L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    (i : Fin q) (u : ℝ) :
    0≤effectiveSpokeRightStep hq ν i u ∧ effectiveSpokeRightStep hq ν i u≤1 := by
  have A := effective_lifetime_tail_bounds (ν (.inl (i.castLE hq).succ.rev)) u
  have B := effective_lifetime_tail_bounds (ν (.inr (i.castLE hq).rev)) u
  exact ⟨mul_nonneg A.1 B.1,((mul_le_of_le_one_left B.1 A.2).trans B.2)⟩

theorem effective_proxy_product_unit {x y : ℝ} (hx : x∈Icc (0:ℝ) 1)
    (hy : y∈Icc (0:ℝ) 1) : x*y∈Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1,((mul_le_of_le_one_left hy.1 hx.2).trans hy.2)⟩

theorem effective_proxy_open_spoke_kernel_measured {L p q : ℕ} (h : p+1+(q+1)=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)] (t s : ℝ) :
    Measurable (Function.uncurry (effectiveProxyOpenSpokeKernel h ν t s)) ∧
      ∀ a b,effectiveProxyOpenSpokeKernel h ν t s a b∈Icc (0:ℝ) 1 := by
  have hL (i : Fin p) : Measurable (effectiveSpokeLeftStep (show p≤L by omega) ν i) :=
    (effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _)
  have hR (i : Fin q) : Measurable (effectiveSpokeRightStep (show q≤L by omega) ν i) :=
    (effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _)
  constructor
  · unfold Function.uncurry effectiveProxyOpenSpokeKernel
    dsimp only
    let m := offLifetimeTail (ν (.inl ⟨p+1,by omega⟩))
    have hm : Measurable m := effective_offLifetimeTail_measurable _
    have hmax := hm.comp ((continuous_fst.max continuous_snd).measurable)
    have hmin := hm.comp ((continuous_fst.min continuous_snd).measurable)
    have hFst : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
    have hSnd : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
    have hA := (effective_offLifetimeTail_measurable (ν (.inr ⟨p,by omega⟩))).comp hFst
    have hB := (effective_offLifetimeTail_measurable (ν (.inr ⟨p+1,by omega⟩))).comp hSnd
    have hML := (effective_proxy_uniform_arm_param_measurable _ hL t).comp hFst
    have hMR := (effective_proxy_uniform_arm_param_measurable _ hR s).comp hSnd
    exact (((hmax.mul (measurable_const.sub hmin)).mul hA).mul hB).mul
      (measurable_const.mul hML) |>.mul (measurable_const.mul hMR)
  · intro a b
    let m := offLifetimeTail (ν (.inl ⟨p+1,by omega⟩))
    have ht := effective_lifetime_tail_bounds (ν (.inl 0)) t
    have hs := effective_lifetime_tail_bounds (ν (.inl (Fin.last L))) s
    have hM := effective_lifetime_tail_bounds (ν (.inl ⟨p+1,by omega⟩)) (max a b)
    have hm := effective_lifetime_tail_bounds (ν (.inl ⟨p+1,by omega⟩)) (min a b)
    have hd : 1-m (min a b)∈Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr hm.2,sub_le_self _ hm.1⟩
    have hA := effective_lifetime_tail_bounds (ν (.inr ⟨p,by omega⟩)) a
    have hB := effective_lifetime_tail_bounds (ν (.inr ⟨p+1,by omega⟩)) b
    have hUL := effective_proxy_uniform_arm_unit _ hL
      (effective_proxy_left_step_unit (by omega) ν) a t
    have hUR := effective_proxy_uniform_arm_unit _ hR
      (effective_proxy_right_step_unit (by omega) ν) b s
    unfold effectiveProxyOpenSpokeKernel
    exact effective_proxy_product_unit
      (effective_proxy_product_unit
        (effective_proxy_product_unit (effective_proxy_product_unit
          (effective_proxy_product_unit hM hd) hA) hB)
        (effective_proxy_product_unit ht hUL))
      (effective_proxy_product_unit hs hUR)

#print axioms effective_proxy_open_spoke_kernel_measured
end
end JSP960.TrueFourCycle
