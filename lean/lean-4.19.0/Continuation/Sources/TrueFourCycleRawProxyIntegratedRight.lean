module

-- Unverified source: cumulative physical-time comparison without norm differentiability.
public import TrueFourCycleRawProxyVolterraFactor
@[expose] public section

/-! The norm of the difference has only a right derivative in general.
We use the one-sided fencing lemma on [a,1] for each a>0, then close
the endpoint by continuity. This avoids claiming differentiability of
the L1 norm at its zeros or assuming a right derivative at t=0. -/
namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
open scoped Interval Topology
noncomputable section

theorem raw_proxy_right_derivative_endpoint_nonincrease (f : ℝ→ℝ) (hf : Continuous f)
    (h : ∀ t∈Ioo (0:ℝ) 1,∃ v≤0,HasDerivWithinAt f v (Ici t) t) :
    f 1≤f 0 := by
  classical
  let A := {a : ℝ | f 1≤f a}
  have hClosed : IsClosed A := isClosed_le continuous_const hf
  have hSub : Ioo (0:ℝ) 1⊆A := by
    intro a ha
    have hDomain : ∀ t∈Ico a (1:ℝ), t∈Ioo (0:ℝ) 1 := by
      intro t ht
      exact ⟨ha.1.trans_le ht.1,ht.2⟩
    choose v hv hd using fun t : Ico a (1:ℝ)=>h t.val (hDomain t.val t.property)
    let V (t : ℝ) := if ht : t∈Ico a (1:ℝ) then v ⟨t,ht⟩ else 0
    have hV (t : ℝ) (ht : t∈Ico a (1:ℝ)) :
        HasDerivWithinAt f (V t) (Ici t) t := by simpa only [V,dite_eq_left ht] using hd ⟨t,ht⟩
    have hV₀ (t : ℝ) (ht : t∈Ico a (1:ℝ)) : V t≤0 := by
      simpa only [V,dite_eq_left ht] using hv ⟨t,ht⟩
    exact image_le_of_deriv_right_le_deriv_boundary (B:=fun _ : ℝ=>f a) (B':=fun _ : ℝ=>0)
      hf.continuousOn hV
      (le_rfl : f a≤f a) continuous_const.continuousOn
      (fun _ _=>hasDerivWithinAt_const _ _ _) hV₀ ⟨ha.2.le,le_rfl⟩
  have hCl := closure_minimal hSub hClosed
  rw [closure_Ioo zero_ne_one] at hCl
  exact hCl (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)

theorem raw_proxy_right_integrating_factor (Y k b : ℝ→ℝ)
    (hY : Continuous Y) (hk : Continuous k) (hb : Continuous b)
    (h0 : Y 0=0) (hk0 : ∀ t∈Icc (0:ℝ) 1,0≤k t) (hb0 : ∀ t∈Icc (0:ℝ) 1,0≤b t)
    (hDiff : ∀ t∈Ioo (0:ℝ) 1,
      ∃ v≤k t*Y t+b t,HasDerivWithinAt Y v (Ici t) t) :
    Y 1 ≤ Real.exp (∫ s in (0:ℝ)..1,k s)*(∫ s in (0:ℝ)..1,b s) := by
  let K (t : ℝ) := ∫ s in (0:ℝ)..t,k s
  let H (t : ℝ) := Real.exp (-K t)
  let R (t : ℝ) := ∫ s in (0:ℝ)..t,H s*b s
  let P (t : ℝ) := H t*Y t-R t
  have hK (t : ℝ) : HasDerivAt K (k t) t :=
    intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 t)
      hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have hH (t : ℝ) : HasDerivAt H (H t*(-k t)) t := (hK t).neg.exp
  have hHc : Continuous H := continuous_iff_continuousAt.mpr (fun t=>(hH t).continuousAt)
  have hHb : Continuous (fun t=>H t*b t) := hHc.mul hb
  have hR (t : ℝ) : HasDerivAt R (H t*b t) t :=
    intervalIntegral.integral_hasDerivAt_right (hHb.intervalIntegrable 0 t)
      hHb.aestronglyMeasurable.stronglyMeasurableAtFilter hHb.continuousAt
  have hRc : Continuous R := continuous_iff_continuousAt.mpr (fun t=>(hR t).continuousAt)
  have hPc : Continuous P := (hHc.mul hY).sub hRc
  have hP : P 1≤P 0 := raw_proxy_right_derivative_endpoint_nonincrease P hPc (by
    intro t ht
    obtain ⟨v,hv,hd⟩ := hDiff t ht
    refine ⟨H t*(v-k t*Y t-b t),?_ ,?_⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith only [hv])
    · have h := (((hH t).hasDerivWithinAt (s:=Ici t)).mul hd).sub
        ((hR t).hasDerivWithinAt (s:=Ici t))
      convert h using 1
      ring)
  have hP0 : P 0=0 := by simp [P,R,h0]
  rw [hP0] at hP
  have hPay : R 1≤∫ s in (0:ℝ)..1,b s := by
    refine intervalIntegral.integral_mono_on zero_le_one (hHb.intervalIntegrable 0 1)
      (hb.intervalIntegrable 0 1) (fun s hs=>?_ )
    have hKs : 0≤K s :=
      intervalIntegral.integral_nonneg hs.1 (fun x hx=>hk0 x ⟨hx.1,hx.2.trans hs.2⟩)
    have hHs : H s≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hKs)
    exact (mul_le_mul_of_nonneg_right hHs (hb0 s hs)).trans_eq (one_mul _)
  have hHY : H 1*Y 1 ≤ ∫ s in (0:ℝ)..1,b s :=
    (sub_nonpos.mp hP).trans hPay
  have hE : 0<Real.exp (K 1) := Real.exp_pos _
  have hQ : Y 1/Real.exp (K 1) ≤ ∫ s in (0:ℝ)..1,b s := by
    simpa only [H,Real.exp_neg,div_eq_inv_mul] using hHY
  simpa only [K,mul_comm] using (div_le_iff₀ hE).mp hQ

#print axioms raw_proxy_right_integrating_factor
end
end JSP960.TrueFourCycle
