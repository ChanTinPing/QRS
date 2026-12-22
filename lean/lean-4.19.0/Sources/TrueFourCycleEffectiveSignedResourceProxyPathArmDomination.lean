module

public import TrueFourCycleEffectiveSignedResourceProxyPathWeightedArmTime
public import TrueFourCycleEffectiveSharedSpokeOrdinaryArms
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset intervalIntegral JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section

/-- Clock-order averaging under a heterogeneous family of ordinary
two-life step weights preserves the factorial normalization. -/
theorem effective_proxy_uniform_arm_dominated
    (k : ℕ) {D a b α : ℝ} (hD : 0<D) (ha : 0≤a) (hab : a≤b)
    (hb : effectiveLinkPhysicalTime D b≤1)
    (w : Fin k→ℝ→ℝ) (hM : ∀ i,Measurable (w i))
    (h₁ : ∀ i t,0≤w i t ∧ w i t≤1)
    (hW : ∀ i,∀ t∈Icc (effectiveLinkPhysicalTime D a) (effectiveLinkPhysicalTime D b),
       w i t≤α*effectiveProxySafeProfile D t^2) :
    0≤effectiveUniformArmMass w (effectiveLinkPhysicalTime D a) (effectiveLinkPhysicalTime D b) ∧
    effectiveUniformArmMass w (effectiveLinkPhysicalTime D a) (effectiveLinkPhysicalTime D b) ≤
      α^k*((b-a)^k/((k.factorial:ℝ)*D^k)) := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let P := Measure.pi (fun _ : Fin k=>clockMeasure)
  let A := effectiveLinkPhysicalTime D a
  let B := effectiveLinkPhysicalTime D b
  let Q := effectiveProxySafeProfile D
  let L := fun x : Fin k→ℝ=>if EffectiveOrderedMarkWindow x k A B then ∏ i,w i (x i) else 0
  let R := fun x : Fin k→ℝ=>if EffectiveOrderedMarkWindow x k A B then ∏ i,Q (x i)^2 else 0
  have h₀ (x : Fin k→ℝ) : 0≤L x := by
    unfold L
    split
    · exact Finset.prod_nonneg (fun i _=>(h₁ i _).1)
    · norm_num
  have hI₁ : Integrable L P := by
    have hMeas : Measurable L := Measurable.ite (effective_ordered_arm_window_measurable A B)
      (Finset.measurable_prod _ (fun i _=>(hM i).comp (measurable_pi_apply i))) measurable_const
    refine (integrable_const (μ:=P) (1:ℝ)).mono' hMeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x=>?_))
    rw [Real.norm_eq_abs,abs_of_nonneg (h₀ x)]
    unfold L
    split
    · exact Finset.prod_le_one₀ (fun i _=>(h₁ i _).1) (fun i _=>(h₁ i _).2)
    · norm_num
  have hBound (t : ℝ) : Q t^2≤1 := by
    have h0 : 0 ≤ max (0:ℝ) t := le_max_left _ _
    have hS : 1≤Real.sqrt (1+2*D*max 0 t) := by
      simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt
        (show (1:ℝ)≤1+2*D*max 0 t from le_add_of_nonneg_right (by positivity)))
    have hq : Q t≤1 := by
      unfold Q effectiveProxySafeProfile effectiveLinkPhysicalProfile
      exact (div_le_iff₀ (by positivity)).mpr (by simpa using hS)
    have hp : 0≤Q t := by unfold Q effectiveProxySafeProfile effectiveLinkPhysicalProfile; positivity
    exact (pow_le_pow_left₀ hp hq 2).trans_eq (by norm_num)
  have hI₂ : Integrable R P := by
    have hMeas : Measurable R := Measurable.ite (effective_ordered_arm_window_measurable A B)
      (Finset.measurable_prod _ (fun i _=>((effective_proxy_safe_profile_cont hD).pow 2).measurable.comp
        (measurable_pi_apply i))) measurable_const
    refine (integrable_const (μ:=P) (1:ℝ)).mono' hMeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x=>?_))
    unfold R
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg fun i _=>sq_nonneg (Q (x i)))]
      exact Finset.prod_le_one₀ (fun i _=>sq_nonneg _) (fun i _=>hBound (x i))
    · simp
  have hUp (x : Fin k→ℝ) : L x≤α^k*R x := by
    by_cases hx : EffectiveOrderedMarkWindow x k A B
    · simp only [L,R,hx,ite_true]
      calc
        _ ≤ ∏ i,α*Q (x i)^2 := by
          refine Finset.prod_le_prod₀ (fun i _=>(h₁ i _).1) (fun i _=>?_ )
          exact hW i _ ⟨(hx.2 i i.isLt).le,(hx.1.1 i i.isLt).le⟩
        _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    · simp [L,R,hx]
  change 0≤∫ x,L x ∂P ∧ _
  refine ⟨integral_nonneg h₀,?_⟩
  change (∫ x,L x ∂P)≤_
  calc
    _ ≤ ∫ x,α^k*R x ∂P :=
      integral_mono hI₁ (hI₂.const_mul _) hUp
    _ = _ := by
      rw [MeasureTheory.integral_const_mul]
      exact congrArg (fun y=>α^k*y) (effective_proxy_ordered_arm_Q_squared k hD ha hab hb)

#print axioms effective_proxy_uniform_arm_dominated
end
end JSP960.TrueFourCycle

