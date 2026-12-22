module

public import TrueFourCycleEffectiveSignedResourceProxyPathArmDomination
public import TrueFourCycleEffectiveFactorPathWeights
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset intervalIntegral JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section

theorem effective_proxy_life_two_step_majorant
    (S T : Measure ℝ) [IsProbabilityMeasure S] [IsProbabilityMeasure T]
    {D κ t : ℝ}
    (hS : offLifetimeTail S t≤κ*effectiveProxySafeProfile D t)
    (hT : offLifetimeTail T t≤κ*effectiveProxySafeProfile D t) :
    offLifetimeTail S t*offLifetimeTail T t≤κ^2*effectiveProxySafeProfile D t^2 := by
  exact (mul_le_mul hS hT (effective_lifetime_tail_bounds T t).1
    ((effective_lifetime_tail_bounds S t).1.trans hS)).trans_eq (by ring)

theorem effective_proxy_path_left_arm_bound
    {L k : ℕ} (hk : k≤L) (ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ e,IsProbabilityMeasure (ν e)] {D a b κ : ℝ}
    (hD : 0<D) (ha : 0≤a) (hab : a≤b) (hb : effectiveLinkPhysicalTime D b≤1)
    (hM : ∀ e,Measurable (offLifetimeTail (ν e)))
    (hQ : ∀ e,∀ t∈Icc (effectiveLinkPhysicalTime D a) (effectiveLinkPhysicalTime D b),
      offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let A := effectiveLinkPhysicalTime D a
    let B := effectiveLinkPhysicalTime D b
    let x := ∫ w,effectiveSpokeLeftArm ν B A w ∂(Measure.pi fun _ : Fin k=>clockMeasure)
    0≤x ∧ x≤offLifetimeTail (ν (.inl 0)) B*
      ((κ^2)^k*((b-a)^k/((k.factorial:ℝ)*D^k))) := by
  intro A B x
  have hx : x = offLifetimeTail (ν (.inl 0)) B*effectiveUniformArmMass (effectiveSpokeLeftStep hk ν) A B :=
    (effective_spoke_ordinary_arm_mass hk hk ν B B A A).1
  rw [hx]
  let w := effectiveSpokeLeftStep hk ν
  have hB (i : Fin k) (t : ℝ) : 0≤w i t ∧ w i t≤1 := by
    have H := effective_lifetime_tail_bounds (ν (.inl (i.castLE hk).succ)) t
    have K := effective_lifetime_tail_bounds (ν (.inr (i.castLE hk))) t
    exact ⟨mul_nonneg H.1 K.1,((mul_le_of_le_one_left K.1 H.2).trans K.2)⟩
  have hCont (i : Fin k) : Measurable (w i) :=
    (hM (.inl (i.castLE hk).succ)).mul (hM (.inr (i.castLE hk)))
  have H := effective_proxy_uniform_arm_dominated k hD ha hab hb w hCont hB
    (fun i t ht=> effective_proxy_life_two_step_majorant _ _
      (hQ (.inl (i.castLE hk).succ) t ht) (hQ (.inr (i.castLE hk)) t ht))
  exact ⟨mul_nonneg (effective_lifetime_tail_bounds _ _).1 H.1,
    mul_le_mul_of_nonneg_left H.2 (effective_lifetime_tail_bounds _ _).1⟩

theorem effective_proxy_path_right_arm_bound
    {L k : ℕ} (hk : k≤L) (ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ e,IsProbabilityMeasure (ν e)] {D a b κ : ℝ}
    (hD : 0<D) (ha : 0≤a) (hab : a≤b) (hb : effectiveLinkPhysicalTime D b≤1)
    (hM : ∀ e,Measurable (offLifetimeTail (ν e)))
    (hQ : ∀ e,∀ t∈Icc (effectiveLinkPhysicalTime D a) (effectiveLinkPhysicalTime D b),
      offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let A := effectiveLinkPhysicalTime D a
    let B := effectiveLinkPhysicalTime D b
    let x := ∫ w,effectiveSpokeRightArm ν B A w ∂(Measure.pi fun _ : Fin k=>clockMeasure)
    0≤x ∧ x≤offLifetimeTail (ν (.inl (Fin.last L))) B*
      ((κ^2)^k*((b-a)^k/((k.factorial:ℝ)*D^k))) := by
  intro A B x
  have hx : x = offLifetimeTail (ν (.inl (Fin.last L))) B*effectiveUniformArmMass (effectiveSpokeRightStep hk ν) A B :=
    (effective_spoke_ordinary_arm_mass hk hk ν B B A A).2
  rw [hx]
  let w := effectiveSpokeRightStep hk ν
  have hB (i : Fin k) (t : ℝ) : 0≤w i t ∧ w i t≤1 := by
    have H := effective_lifetime_tail_bounds (ν (.inl (i.castLE hk).succ.rev)) t
    have K := effective_lifetime_tail_bounds (ν (.inr (i.castLE hk).rev)) t
    exact ⟨mul_nonneg H.1 K.1,((mul_le_of_le_one_left K.1 H.2).trans K.2)⟩
  have hCont (i : Fin k) : Measurable (w i) :=
    (hM (.inl (i.castLE hk).succ.rev)).mul (hM (.inr (i.castLE hk).rev))
  have H := effective_proxy_uniform_arm_dominated k hD ha hab hb w hCont hB
    (fun i t ht=> effective_proxy_life_two_step_majorant _ _
      (hQ (.inl (i.castLE hk).succ.rev) t ht) (hQ (.inr (i.castLE hk).rev) t ht))
  exact ⟨mul_nonneg (effective_lifetime_tail_bounds _ _).1 H.1,
    mul_le_mul_of_nonneg_left H.2 (effective_lifetime_tail_bounds _ _).1⟩

#print axioms effective_proxy_path_left_arm_bound
end
end JSP960.TrueFourCycle

