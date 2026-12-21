module

public import TrueFourCycleEffectiveTapeFactorization
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

theorem effective_integral_mark_functions_from_disjoint_readsets {I : Type*} [Fintype I]
    (μ : I→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : I→Prop) [DecidablePred p]
    (f g : (I→ℝ)→ℝ)
    (hf : ∀ x y : I → ℝ, (∀ i, p i → x i = y i) → f x = f y)
    (hg : ∀ x y : I → ℝ, (∀ i, (¬ p i) → x i = y i) → g x = g y) :
    (∫ x, f x*g x ∂Measure.pi μ)=(∫ x, f x ∂Measure.pi μ)*(∫ x, g x ∂Measure.pi μ) := by
  let u (x : Subtype p→ℝ) (i : I) : ℝ := if hi:p i then x ⟨i,hi⟩ else 0
  let v (x : {i // ¬p i}→ℝ) (i : I) : ℝ := if hi:¬p i then x ⟨i,hi⟩ else 0
  let F := f ∘ u
  let G := g ∘ v
  have hfEq (x : I→ℝ) : F (fun i : Subtype p=>x i)=f x := by
    apply hf
    intro i hi
    simp [u,hi]
  have hgEq (x : I→ℝ) : G (fun i : {i // ¬p i}=>x i)=g x := by
    apply hg
    intro i hi
    simp [v,hi]
  have hJ := effective_integral_disjoint_mark_weights μ p F G
  have hF := effective_integral_disjoint_mark_weights μ p F (fun _=>1)
  have hG := effective_integral_disjoint_mark_weights μ p (fun _=>1) G
  simp only [hfEq,hgEq,one_mul,mul_one,integral_const,measure_univ,ENNReal.toReal_one,
    one_smul] at hJ hF hG
  simp [Measure.real] at hF hG
  rw [hF,hG,hJ]

#print axioms effective_integral_mark_functions_from_disjoint_readsets
end
end JSP960.TrueFourCycle
