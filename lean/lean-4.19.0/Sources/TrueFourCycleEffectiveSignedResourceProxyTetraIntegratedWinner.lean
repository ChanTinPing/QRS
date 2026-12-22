module

public import TrueFourCycleEffectiveSignedResourceProxyTetraBareBill
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
noncomputable section

/-- A winner is eligible at its own time and avoids the union of the
two earlier competitors; the double term uses the same shared life.
An exact double-term formula is unnecessary for the upper loss. -/
theorem effective_proxy_tetra_integrated_winner
    {D u : ℝ} (hD : 0<D) (hu : 0≤u)
    (M Z R₁ R₂ P₁ P₂ : ℝ→ℝ)
    (hMc : Continuous M) (hZc : Continuous Z)
    (hR₁c : Continuous R₁) (hR₂c : Continuous R₂)
    (hP₁c : Continuous P₁) (hP₂c : Continuous P₂)
    (hM : ∀ x∈Icc 0 (effectiveLinkPhysicalTime D u),
      0≤M x ∧ M x≤4*effectiveProxySafeProfile D x^2)
    (hR₁ : ∀ x∈Icc 0 (effectiveLinkPhysicalTime D u),0≤R₁ x ∧ R₁ x≤1)
    (hR₂ : ∀ x∈Icc 0 (effectiveLinkPhysicalTime D u),0≤R₂ x ∧ R₂ x≤1)
    (hP₁ : ∀ x∈Icc 0 (effectiveLinkPhysicalTime D u),
      0≤P₁ x ∧ P₁ x≤2*effectiveProxySafeProfile D x)
    (hP₂ : ∀ x∈Icc 0 (effectiveLinkPhysicalTime D u),
      0≤P₂ x ∧ P₂ x≤2*effectiveProxySafeProfile D x)
    (hZ : ∀ x∈Icc 0 (effectiveLinkPhysicalTime D u), 0≤Z x ∧ Z x≤1 ∧
      1-Z x≤(∫ y in (0:ℝ)..x,R₁ y*P₁ y)+(∫ y in (0:ℝ)..x,R₂ y*P₂ y)) :
    let t:=effectiveLinkPhysicalTime D u
    let w:=∫ x in (0:ℝ)..t,M x*Z x
    let b:=∫ x in (0:ℝ)..t,M x
    b≤4*u/D ∧ 0≤w ∧ w≤b ∧ |w-b|≤16*Real.exp u/D^2 := by
  dsimp only
  let t:=effectiveLinkPhysicalTime D u
  have ht : 0≤t := by
    unfold t effectiveLinkPhysicalTime
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
  let F₁ := fun x : ℝ=>∫ y in (0:ℝ)..x,R₁ y*P₁ y
  let F₂ := fun x : ℝ=>∫ y in (0:ℝ)..x,R₂ y*P₂ y
  have hC (f : ℝ→ℝ) (hf : Continuous f) : Continuous (fun a=>∫ s in (0:ℝ)..a,f s) :=
    effective_proxy_mixed_source_continuous (I:=Unit) (T:=Unit) (fun _ s _ _=>f s) () () (hf.comp continuous_snd)
  have hF₁ : Continuous F₁ := hC _ (hR₁c.mul hP₁c)
  have hF₂ : Continuous F₂ := hC _ (hR₂c.mul hP₂c)
  have hw0 : 0≤∫ x in (0:ℝ)..t,M x*Z x :=
    intervalIntegral.integral_nonneg ht (fun x hx=>mul_nonneg (hM x hx).1 (hZ x hx).1)
  have hw : (∫ x in (0:ℝ)..t,M x*Z x)≤∫ x in (0:ℝ)..t,M x :=
    intervalIntegral.integral_mono_on ht ((hMc.mul hZc).intervalIntegrable _ _) (hMc.intervalIntegrable _ _)
      (fun x hx=>mul_le_of_le_one_right (hM x hx).1 (hZ x hx).2.1)
  refine ⟨effective_proxy_tetra_bare_upper hD hu M hMc (fun x hx=>(hM x hx).2),hw0,hw,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hw),neg_sub]
  calc
    _ = ∫ x in (0:ℝ)..t, M x*(1-Z x) := by
      simp_rw [mul_sub,mul_one]
      rw [intervalIntegral.integral_sub (g := fun x => M x * Z x)
        (hMc.intervalIntegrable _ _) ((hMc.mul hZc).intervalIntegrable _ _)]
    _ ≤ ∫ x in (0:ℝ)..t, M x*(F₁ x+F₂ x) :=
      intervalIntegral.integral_mono_on ht ((hMc.mul (continuous_const.sub hZc)).intervalIntegrable _ _)
        ((hMc.mul (hF₁.add hF₂)).intervalIntegrable _ _)
        (fun x hx=>mul_le_mul_of_nonneg_left (hZ x hx).2.2 (hM x hx).1)
    _ = (∫ x in (0:ℝ)..t,M x*F₁ x)+(∫ x in (0:ℝ)..t,M x*F₂ x) := by
      simp_rw [mul_add]
      exact intervalIntegral.integral_add ((hMc.mul hF₁).intervalIntegrable _ _) ((hMc.mul hF₂).intervalIntegrable _ _)
    _ ≤ _ := by
      have A := effective_proxy_tetra_competitor_upper hD hu M R₁ P₁ hMc hR₁c hP₁c hM hR₁ hP₁
      have B := effective_proxy_tetra_competitor_upper hD hu M R₂ P₂ hMc hR₂c hP₂c hM hR₂ hP₂
      exact (add_le_add A B).trans (by
        rw [← add_div]
        apply (div_le_div_iff_of_pos_right (by positivity : 0<D^2)).2
        linarith)

#print axioms effective_proxy_tetra_integrated_winner
end
end JSP960.TrueFourCycle

