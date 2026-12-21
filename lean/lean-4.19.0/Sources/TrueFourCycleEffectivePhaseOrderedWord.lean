module

public import TrueFourCycleEffectivePhysicalAnchorPositiveCaps
public import TrueFourCycleEffectiveDuplicatePhaseTotal
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectivePhaseWordProduct (W : ℝ→Matrix I I ℝ) :
    (k : ℕ)→(Fin k→ℝ)→Matrix I I ℝ
  | 0,_ => 1
  | k+1,w => W (w 0)*effectivePhaseWordProduct W k (fun i=>w i.succ)

theorem effective_phase_word_product_marginals (W : ℝ→Matrix I I ℝ) {C : ℝ} (hC : 0≤C)
    (hW₁ : ∀ t i,rowAbs (W t) i≤C) (hW₂ : ∀ t j,columnAbs (W t) j≤C)
    (k : ℕ) (w : Fin k→ℝ) :
    (∀ i,rowAbs (effectivePhaseWordProduct W k w) i≤C^k) ∧
      ∀ j,columnAbs (effectivePhaseWordProduct W k w) j≤C^k := by
  induction k with
  | zero =>
    constructor <;> intro i <;>
      simp [effectivePhaseWordProduct,rowAbs,columnAbs, Matrix.one_apply,abs_ite,eq_comm]
  | succ k ih =>
    rw [effectivePhaseWordProduct]
    obtain ⟨h1,h2⟩ := ih (fun i=>w i.succ)
    constructor
    · intro i
      simpa only [pow_succ',rowAbs] using effective_row_budget_matrix_mul _ _
        (pow_nonneg hC k) (hW₁ _) h1 i
    · intro j
      simpa only [pow_succ',columnAbs] using effective_column_budget_matrix_mul _ _
        hC (hW₂ _) h2 j

theorem effective_phase_word_product_continuous (W : ℝ→Matrix I I ℝ) (hW : Continuous W) (k : ℕ) :
    Continuous (effectivePhaseWordProduct W k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact ((hW.comp (continuous_apply 0)).mul (ih.comp
      (continuous_pi (fun i : Fin k=>continuous_apply i.succ))))

theorem effective_phase_ordered_word_factorial (W : ℝ→Matrix I I ℝ) (hW : Continuous W)
    {C S : ℝ} (hC : 0≤C) (hS : 0≤S)
    (hW₁ : ∀ t i,rowAbs (W t) i≤C) (hW₂ : ∀ t j,columnAbs (W t) j≤C)
    (k : ℕ) :
    let P := effectiveEntryIntegral (effectiveOrderedPhaseMeasure k S) (effectivePhaseWordProduct W k)
    (∀ i,rowAbs P i≤(C*S)^k/(k.factorial:ℝ)) ∧
      ∀ j,columnAbs P j≤(C*S)^k/(k.factorial:ℝ) := by
  let μ := effectiveOrderedPhaseMeasure k S
  let F := effectivePhaseWordProduct W k
  have hB (w : Fin k→ℝ) := effective_phase_word_product_marginals W hC hW₁ hW₂ k w
  have hI (i j : I) : Integrable (fun w=>F w i j) μ := by
    have hm := ((continuous_apply j).comp ((continuous_apply i).comp
      (effective_phase_word_product_continuous W hW k))).measurable
    apply (integrable_const (C^k)).mono' hm.aestronglyMeasurable
    filter_upwards [] with w
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (f:=fun l=>|F w i l|) (fun l _=>abs_nonneg _) (mem_univ j)).trans
      ((hB w).1 i)
  have hEval : ∫ _ : Fin k→ℝ,C^k ∂μ = (C*S)^k/(k.factorial:ℝ) := by
    rw [integral_const,show μ.real Set.univ=S^k/(k.factorial:ℝ) from effective_ordered_phase_measure_real k hS,
      smul_eq_mul,mul_pow]
    ring
  refine ⟨fun i=>?_,fun j=>?_⟩
  · have h := effective_column_entry_integral μ (fun w=>(F w)ᵀ) (fun _=>C^k) (integrable_const _)
      i (fun j=>hI i j) (Filter.Eventually.of_forall (fun w=>(hB w).1 i))
    exact h.trans_eq hEval
  · exact (effective_column_entry_integral μ F (fun _=>C^k) (integrable_const _)
      j (fun i=>hI i j) (Filter.Eventually.of_forall (fun w=>(hB w).2 j))).trans_eq hEval

#print axioms effective_phase_ordered_word_factorial
end
end JSP960.TrueFourCycle
