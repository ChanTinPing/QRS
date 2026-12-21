module

public import SATReverseContinuousForward
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
@[expose] public section

/-! One and the same actual cavity factor enters both fresh draws.
The forward relevance weight has a second-moment budget from one
ordinary inverse-gap moment, with no restriction on report size. -/
noncomputable section
open MeasureTheory Set Filter
namespace Response.SATModel.ReverseReport

def forwardWeight (ξ : Measure InteriorField) (z : InteriorField × InteriorField) : ℝ :=
  (∫ x,fieldInverse x ∂ξ)*(testB z.1 z.2)^8

theorem power_weight_bound {c u v : ℝ} (hc : 0≤c) (hu : 0≤u) (hv : 0≤v) :
    (c*(max u v)^8)^2 ≤ c^18+u^18+v^18 := by
  let b := max (max c u) v
  have hb : 0≤b := hc.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hb1 : c≤b := (le_max_left _ _).trans (le_max_left _ _)
  have hb2 : u≤b := (le_max_right _ _).trans (le_max_left _ _)
  have hb3 : v≤b := le_max_right _ _
  have ha : c*(max u v)^8 ≤ b*b^8 :=
    mul_le_mul hb1 (pow_le_pow_left₀ (hu.trans (le_max_left _ _)) (max_le hb2 hb3) _)
      (pow_nonneg (hu.trans (le_max_left _ _)) _) hb
  have hx : 0≤c*(max u v)^8 := mul_nonneg hc (pow_nonneg (hu.trans (le_max_left _ _)) _)
  refine (pow_le_pow_left₀ hx ha 2).trans ?_
  rw [show (b*b^8)^2=b^18 by ring]
  unfold b
  rcases le_total c u with h|h <;> rcases le_total (max c u) v with k|k
  · rw [max_eq_right k]
    exact le_add_of_nonneg_left (add_nonneg (pow_nonneg hc _) (pow_nonneg hu _))
  · rw [max_eq_left k,max_eq_right h]
    exact (le_add_of_nonneg_left (pow_nonneg hc _)).trans (le_add_of_nonneg_right (pow_nonneg hv _))
  · rw [max_eq_right k]
    exact le_add_of_nonneg_left (add_nonneg (pow_nonneg hc _) (pow_nonneg hu _))
  · rw [max_eq_left k,max_eq_left h]
    exact (le_add_of_nonneg_right (pow_nonneg hu _)).trans (le_add_of_nonneg_right (pow_nonneg hv _))

theorem forwardWeight_second
    (ξ : Measure InteriorField) [IsProbabilityMeasure ξ]
    (hH : Integrable fieldInverse ξ) (h18 : Integrable (fun x => (fieldInverse x)^18) ξ) :
    Integrable (fun z => (forwardWeight ξ z)^2) (ξ.prod ξ) ∧
      (∫ z,(forwardWeight ξ z)^2 ∂ξ.prod ξ) ≤ 3*(∫ x,(fieldInverse x)^18 ∂ξ) := by
  let c := ∫ x,fieldInverse x ∂ξ
  let B := ∫ x,(fieldInverse x)^18 ∂ξ
  let w := fun z : InteriorField × InteriorField => (forwardWeight ξ z)^2
  have hc : 0≤c := integral_nonneg fieldInverse_nonneg
  have hp : c^18 ≤ B :=
    (convexOn_pow (𝕜 := ℝ) 18).map_integral_le (continuous_pow 18).continuousOn
      isClosed_Ici (Eventually.of_forall fieldInverse_nonneg) hH h18
  have hw0 (z : InteriorField × InteriorField) : 0≤w z := sq_nonneg _
  have hm : Measurable w :=
    (measurable_const.mul (((fieldInverse_measurable.comp measurable_fst).max
      (fieldInverse_measurable.comp measurable_snd)).pow_const 8)).pow_const 2
  have h1 := h18.comp_fst ξ
  have h2 := h18.comp_snd ξ
  have hA : Integrable (fun z : InteriorField × InteriorField =>
      c^18+(fieldInverse z.1)^18+(fieldInverse z.2)^18) (ξ.prod ξ) :=
    ((integrable_const (c^18)).add h1).add h2
  have hb (z : InteriorField × InteriorField) :
      w z ≤ c^18+(fieldInverse z.1)^18+(fieldInverse z.2)^18 :=
    power_weight_bound hc (fieldInverse_nonneg _) (fieldInverse_nonneg _)
  have hw := hA.mono' hm.aestronglyMeasurable (Eventually.of_forall (fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hw0 z)]
    exact hb z))
  refine ⟨hw,?_⟩
  have h := integral_mono hw hA hb
  have hI₁ : ∫ z : InteriorField × InteriorField,(fieldInverse z.1)^18 ∂ξ.prod ξ = B := by
    rw [integral_fun_fst (fun x => (fieldInverse x)^18)]
    simp [B]
  have hI₂ : ∫ z : InteriorField × InteriorField,(fieldInverse z.2)^18 ∂ξ.prod ξ = B := by
    rw [integral_fun_snd (fun x => (fieldInverse x)^18)]
    simp [B]
  have h12 : Integrable (fun z : InteriorField × InteriorField => c^18+(fieldInverse z.1)^18)
      (ξ.prod ξ) := (integrable_const _).add h1
  have hC : (∫ _z : InteriorField × InteriorField,c^18 ∂ξ.prod ξ) = c^18 := by simp
  rw [integral_add h12 h2,integral_add (integrable_const (c^18)) h1,hC,hI₁,hI₂] at h
  exact h.trans (by linarith only [hp])

#print axioms forwardWeight_second
end Response.SATModel.ReverseReport
