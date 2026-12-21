module

public import SATReverseActualVariableSeries
@[expose] public section

/-! Insert an independent *bare* sibling, treating the product as
one bit source before any conditioning on its outgoing bit. This
is not an assertion of independence for the selected bits. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory Filter ProbabilityTheory
namespace Response.SATModel.ReverseReport

variable {A T U V : Type*} [MeasurableSpace A] [MeasurableSpace T] [MeasurableSpace U]
  [MeasurableSpace V]

def siblingRefreshBill (ξ : Measure A) (x : A→InteriorField) (θ : Measure V) (z : V→ℝ)
    (ν τ : Measure U) (y : U→ℝ) (b : Bool) : ℝ≥0∞ :=
  reverseRefreshBill ξ x (ν.prod θ) (τ.prod θ) (fun u=>z u.2*y u.1) b

theorem siblingRefreshBill_bound
    (ξ : Measure A) [IsProbabilityMeasure ξ] {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    (θ : Measure V) [IsProbabilityMeasure θ]
    {z : V→ℝ} (hz : Measurable z) (hZ : ∀ u,z u∈Icc 0 1)
    {μ : Measure T} [IsProbabilityMeasure μ] {ν τ : Measure U} [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    {l r : T→U} (hl : MeasurePreserving l μ ν) (hr : MeasurePreserving r μ τ)
    (hAC : ν ≪ τ) {y : U→ℝ} (hy : Measurable y) (hY : ∀ u,y u∈Icc 0 1) (b : Bool) :
    siblingRefreshBill ξ x θ z ν τ y b ≤ reverseRefreshFactor ξ x *
       ∫⁻ t,ENNReal.ofReal (bernRootSq (y (l t)) (y (r t))) ∂μ := by
  have hM : Measurable (fun u : U×V=>z u.2*y u.1) :=
    (hz.comp measurable_snd).mul (hy.comp measurable_fst)
  have hR (u : U×V) : z u.2*y u.1 ∈ Icc 0 1 :=
    ⟨mul_nonneg (hZ u.2).1 (hY u.1).1,
      (mul_le_of_le_one_right (hZ u.2).1 (hY u.1).2).trans (hZ u.2).2⟩
  have h := reverseRefreshBill_bound ξ hx hH h8 (hl.prod (MeasurePreserving.id θ))
    (hr.prod (MeasurePreserving.id θ)) (hAC.prod (Measure.AbsolutelyContinuous.refl θ))
    hM hR b
  refine h.trans (mul_le_mul' le_rfl ?_)
  let F := fun t=>ENNReal.ofReal (bernRootSq (y (l t)) (y (r t)))
  have hF : Measurable F := by
    have hL := hl.measurable
    have hD := hr.measurable
    unfold F bernRootSq
    fun_prop
  have hfst : MeasurePreserving Prod.fst (μ.prod θ) μ :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  exact (lintegral_mono (g:=F ∘ Prod.fst) (fun t=>ENNReal.ofReal_le_ofReal
    (bernRootSq_thin_nonexpansive (hY (l t.1)) (hY (r t.1)) (hZ t.2)))).trans_eq
    (hfst.lintegral_comp hF)

#print axioms siblingRefreshBill_bound
end Response.SATModel.ReverseReport
