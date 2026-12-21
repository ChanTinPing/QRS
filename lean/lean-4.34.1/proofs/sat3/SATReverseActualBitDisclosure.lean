module

public import SATReverseActualBitRefresh
public import SATReverseWholeReverseDisclosure
@[expose] public section

/-! Compare two old-shape cells after their own bit selections.
The payment uses the ORIGINAL bit mass, never the probability of
the hidden record under the masked law. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory Filter ProbabilityTheory InformationTheory
namespace Response.SATModel.ReverseReport

variable {A T U : Type*} [MeasurableSpace A] [MeasurableSpace T] [MeasurableSpace U]

def reverseRefreshFactor (ξ : Measure A) (x : A→InteriorField) : ℝ≥0∞ :=
  ENNReal.ofReal (40*(∫ a,fieldInverse (x a) ∂ξ)*
    (∫ p : A×A,(testB (x p.1) (x p.2))^8*|(x p.1).val-(x p.2).val|^2 ∂ξ.prod ξ))

def reverseRefreshBill (ξ : Measure A) (x : A→InteriorField)
    (ν τ : Measure U) (y : U→ℝ) (b : Bool) : ℝ≥0∞ :=
  let f := reverseBitLikelihood ν y b ∘ x
  let g := reverseBitLikelihood τ y b ∘ x
  let F := ∫ a,f a ∂ξ
  let G := ∫ a,g a ∂ξ
  ENNReal.ofReal (reverseBitMean ν y b) *
    (ENNReal.ofReal F*klDiv (paidPositiveTilt ξ f F) (paidPositiveTilt ξ g G))

theorem reverseRefreshBill_bound
    (ξ : Measure A) [IsProbabilityMeasure ξ] {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    {μ : Measure T} [IsProbabilityMeasure μ] {ν τ : Measure U} [IsFiniteMeasure τ]
    {l r : T→U} (hl : MeasurePreserving l μ ν) (hr : MeasurePreserving r μ τ)
    (hAC : ν ≪ τ) {y : U→ℝ} (hy : Measurable y) (hY : ∀ u,y u∈Icc 0 1) (b : Bool) :
    reverseRefreshBill ξ x ν τ y b ≤ reverseRefreshFactor ξ x *
       ∫⁻ t,ENNReal.ofReal (bernRootSq (y (l t)) (y (r t))) ∂μ := by
  by_cases hu : 0<reverseBitMean ν y b
  case neg =>
    unfold reverseRefreshBill
    simp only [ENNReal.ofReal_of_nonpos (le_of_not_gt hu),zero_mul,zero_le]
  have hv := reverseBitMean_pos_mono hAC hy hY b hu
  have hL := hy.comp hl.measurable
  have hR := hy.comp hr.measurable
  have hS : 0<reverseBitMean μ (y ∘ l) b := by rw [reverseBitMean_comp hl hy]; exact hu
  have hT : 0<reverseBitMean μ (y ∘ r) b := by rw [reverseBitMean_comp hr hy]; exact hv
  have hb (w z : ℝ) :
      (Real.sqrt (bitMass w b)-Real.sqrt (bitMass z b))^2≤bernRootSq w z := by
    cases b
    · exact le_add_of_nonneg_left (sq_nonneg _)
    · exact le_add_of_nonneg_right (sq_nonneg _)
  have h := paidCavity_reverse_disclosure ξ μ hx
    (reverseBit_measurable hL b) (reverseBit_measurable hR b) hL hR
    (fun t=>bitMass_mem (hY (l t)) b) (fun t=>bitMass_mem (hY (r t)) b)
    (fun t=>hY (l t)) (fun t=>hY (r t)) hS hT
    (fun t=>hb _ _) hH h8
  have hI : Integrable (fun t=>bernRootSq (y (l t)) (y (r t))) μ := by
    have hm : Measurable (fun t=>bernRootSq ((y ∘ l) t) ((y ∘ r) t)) := by
      have hlm := hl.measurable
      have hrm := hr.measurable
      unfold bernRootSq
      fun_prop
    exact (integrable_const (2:ℝ)).mono' hm.aestronglyMeasurable
      (.of_forall fun t=>by
        have hq := bernRootSq_bounded (hY (l t)) (hY (r t))
        rw [Real.norm_of_nonneg hq.1]
        exact hq.2)
  have h0 (t : T) := (bernRootSq_bounded (hY (l t)) (hY (r t))).1
  unfold reverseRefreshBill reverseRefreshFactor
  rw [← reverseBitLikelihood_comp hl hy hY b,← reverseBitLikelihood_comp hr hy hY b,
    ← reverseBitMean_comp hl hy b,← ofReal_integral_eq_lintegral_ofReal hI (.of_forall h0),
    mul_comm (ENNReal.ofReal (40*_*_)),← ENNReal.ofReal_mul (integral_nonneg h0),
    mul_comm _ (40*_*_)]
  exact h

#print axioms reverseRefreshBill_bound
end Response.SATModel.ReverseReport
