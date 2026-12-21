module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeProduct
public import TrueFourCycleEffectiveSignedResourceProxyTetraWinnerStrictFocal
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral JSP960.BookPrivateCavity
noncomputable section

/-- The actual packed tetrahedron, under a conditioned/product life law.
The focal seed must be alive at its queried horizon; the seed product
conditioning theorem supplies the premise literally for each subset J. -/
theorem effective_tetra_native_zero_win_integral
    (μ : TetraPortKey→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (hSeal : ∀ᵐ x ∂Measure.pi μ, t<x (.inl 0))
    (P R W : ℝ→ℝ) (hP : Continuous P) (hR : Continuous R) (hW : Continuous W)
    (hP₀ : EqOn P (offLifetimeTail (μ (.inr 0))) (Icc 0 1))
    (hR₁ : EqOn R (offLifetimeTail (μ (.inl 1))) (Icc 0 1))
    (hW₂ : EqOn W (offLifetimeTail (μ (.inl 2))) (Icc 0 1)) :
    let Ω : Measure ((Fin 3→ℝ)×(TetraPortKey→ℝ)) := (Measure.pi fun _ : Fin 3=>clockMeasure).prod (Measure.pi μ)
    Ω.real {w : ((Fin 3→ℝ)×(TetraPortKey→ℝ)) | winsGate tetraGreedyResources w.1 w.2 0 ∧ w.1 0<t} =
    ∫ x in (0:ℝ)..t,(offLifetimeTail (μ (.inr 1)) x*offLifetimeTail (μ (.inr 2)) x)*
      (1-effectiveProxyTetraRival1 P R x-effectiveProxyTetraRival1 P W x+
        effectiveProxyTetraRival2 P R W x) := by
  intro Ω
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let E := {w : ((Fin 3→ℝ)×(TetraPortKey→ℝ)) | winsGate tetraGreedyResources w.1 w.2 0 ∧ w.1 0<t}
  let F := effectiveTetraWinnerSet ∩ {w : (ℝ×ℝ×ℝ)×EffectiveTetraOtherLives | w.1.1<t}
  let G := Prod.map (fun x : Fin 3→ℝ=>(x 0,x 1,x 2)) effectiveTetraForgetOwnSeed
  let Λ' := (clockMeasure.prod (clockMeasure.prod clockMeasure))
  let μ' := ((μ (.inr 1)).prod (μ (.inr 2))).prod
    ((μ (.inl 1)).prod ((μ (.inl 2)).prod (μ (.inr 0))))
  have hMP : MeasurePreserving G Ω (Λ'.prod μ') :=
    (effective_fin_three_tuple_product (fun _=>clockMeasure)).prod
      (effective_tetra_forget_own_seed_preserving μ)
  have hF : MeasurableSet F := effective_tetra_winner_measurable.inter
    (measurableSet_lt (by fun_prop) measurable_const)
  have hs : ∀ᵐ w : ((Fin 3→ℝ)×(TetraPortKey→ℝ)) ∂Ω, t<w.2 (.inl 0) := by
    have hEvt : MeasurableSet
        {w : (Fin 3→ℝ)×(TetraPortKey→ℝ) | t<w.2 (.inl 0)} :=
      measurableSet_lt measurable_const
        ((measurable_pi_apply (Sum.inl (0:Fin 3) : TetraPortKey)).comp measurable_snd)
    exact (Measure.ae_prod_iff_ae_ae hEvt).2 (Filter.Eventually.of_forall (fun _=>hSeal))
  have hEq : E =ᵐ[Ω] G⁻¹'F := by
    filter_upwards [hs] with w hw
    apply propext
    change (_ ∧ w.1 0<t) ↔ (_ ∧ w.1 0<t)
    constructor
    · rintro ⟨h,g⟩
      exact ⟨(effective_tetra_native_winner_zero_iff w.1 w.2 (g.trans hw)).mp h,g⟩
    · rintro ⟨h,g⟩
      exact ⟨(effective_tetra_native_winner_zero_iff w.1 w.2 (g.trans hw)).mpr h,g⟩
  change Ω.real E = _
  rw [show Ω.real E=(Λ'.prod μ').real F by
    unfold Measure.real
    rw [measure_congr hEq,←hMP.map_eq,Measure.map_apply hMP.measurable hF]]
  unfold F Λ' clockMeasure
  rw [effective_tetra_winner_strict_focal μ' ht]
  exact effective_tetra_literal_winner_product_probability _ _ _ _ _ P R W
    hP hR hW hP₀ hR₁ hW₂ ht

#print axioms effective_tetra_native_zero_win_integral
end
end JSP960.TrueFourCycle

