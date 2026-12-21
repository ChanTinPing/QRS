module

public import TrueFourCycleEffectiveMappedPathCovariance
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

/-- For a path joining two active resources, the third outer resource
lives on an independent passive port. Its survival multiplies the full
signed path covariance, not the absolute sum over clock pivots. -/
theorem effective_passive_product_covariance {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f g : X→ℝ) (h : Y→ℝ) :
    (∫ z : X×Y,f z.1*g z.1*h z.2 ∂P.prod Q) -
      (∫ z : X×Y,f z.1 ∂P.prod Q)*(∫ z : X×Y,g z.1 ∂P.prod Q)*
      (∫ z : X×Y,h z.2 ∂P.prod Q) =
      (∫ y,h y ∂Q)*((∫ x,f x*g x ∂P)-(∫ x,f x ∂P)*(∫ x,g x ∂P)) := by
  have hLeft (b : X→ℝ) : (∫ z : X×Y,b z.1 ∂P.prod Q)=∫ x,b x ∂P := by
    simpa using integral_prod_mul (μ:=P) (ν:=Q) b (fun _=>(1:ℝ))
  have hRight : (∫ z : X×Y,h z.2 ∂P.prod Q)=∫ y,h y ∂Q := by
    simpa using integral_prod_mul (μ:=P) (ν:=Q) (fun _=>(1:ℝ)) h
  rw [hLeft f,hLeft g,hRight,integral_prod_mul (μ:=P) (ν:=Q) (fun x=>f x*g x) h]
  ring

/-- The grouped active-passive effective readout, after its exact
clock-pivot telescope, can now be evaluated by the signed endpoint
probability expansion once the port pack is identified. -/
theorem effective_mapped_passive_path_covariance {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (Q : Measure X) (τ : Measure Y) [IsProbabilityMeasure τ]
    {L : ℕ} (μ : Fin L→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (t s : ℝ) (pack : X→EffectiveProbeTape L×Y)
    (hpack : MeasurePreserving pack Q (((Measure.pi μ).prod (Measure.pi ν)).prod τ))
    (F G H : X→ℝ) (h : Y→ℝ) (hh : Measurable h)
    (hF : ∀ᵐ x ∂Q,F x=effectivePathLeftRead t (pack x).1)
    (hG : ∀ᵐ x ∂Q,G x=effectivePathRightRead s (pack x).1)
    (hH : ∀ᵐ x ∂Q,H x=h (pack x).2) :
    let P := (Measure.pi μ).prod (Measure.pi ν)
    (∫ x,F x*G x*H x ∂Q) - (∫ x,F x ∂Q)*(∫ x,G x ∂Q)*(∫ x,H x ∂Q) =
      (∫ y,h y ∂τ)*(∑ k : Fin (L+1),∑ l : Fin (L+1),((-1:ℝ)^k.val*(-1:ℝ)^l.val)*
        ((P (EffectiveJointProbeEvent k.val l.val t s)).toReal -
          (P (EffectiveLeftProbeEvent k.val t)).toReal*(P (EffectiveRightProbeEvent l.val s)).toReal)) := by
  dsimp only
  have hFGH : (fun x=>F x*G x*H x) =ᵐ[Q] (fun x=>
      effectivePathLeftRead t (pack x).1*effectivePathRightRead s (pack x).1*h (pack x).2) := by
    filter_upwards [hF,hG,hH] with x f g hh
    rw [f,g,hh]
  rw [integral_congr_ae hFGH,integral_congr_ae hF,integral_congr_ae hG,integral_congr_ae hH]
  have hmF := (effective_left_read_measurable (L:=L) t).comp
    (measurable_fst : Measurable (Prod.fst : EffectiveProbeTape L×Y→EffectiveProbeTape L))
  have hmG := (effective_right_read_measurable (L:=L) s).comp
    (measurable_fst : Measurable (Prod.fst : EffectiveProbeTape L×Y→EffectiveProbeTape L))
  have hmH := hh.comp (measurable_snd : Measurable (Prod.snd : EffectiveProbeTape L×Y→Y))
  have p₁ := effective_integral_under_measure_preserving hpack _ hmF
  have p₂ := effective_integral_under_measure_preserving hpack _ hmG
  have p₃ := effective_integral_under_measure_preserving hpack _ hmH
  have pAll := effective_integral_under_measure_preserving hpack _ ((hmF.mul hmG).mul hmH)
  simp only [Function.comp_apply,Pi.mul_apply] at p₁ p₂ p₃ pAll
  rw [pAll,p₁,p₂,p₃,effective_passive_product_covariance,
    effective_finite_path_covariance_expansion t s μ ν]

#print axioms effective_mapped_passive_path_covariance
end
end JSP960.TrueFourCycle
