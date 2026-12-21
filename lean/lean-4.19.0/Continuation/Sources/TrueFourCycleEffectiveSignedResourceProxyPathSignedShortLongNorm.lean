module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedWholeInducedCorrection
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedWordHeadSplit
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCommonMatrixBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- The corrected long norm joins the ordinary short core and the independent
copy subtraction. Each term keeps its appropriate sign until closure at its
fixed ordered spoke endpoints. -/
theorem effective_proxy_signed_short_long_independent_norm
    {g : Graph} {D t : ℝ} (hD : 0 < D)
    (hSort : ∀ e∈g.toFinset,e.1 < e.2)
    (S : Finset ℕ) (d₀ d₁ d₂ : ℕ)
    (law : CutEdge g → Measure ℝ) [∀ e,IsProbabilityMeasure (law e)] :
    let I (v : GraphVertex g) := effectivePhysicalSpoke g v
    let M (v : GraphVertex g) := fun x y => D*effectivePhysicalLink g v D x y
    let P (v : GraphVertex g) (L : ℕ) (x y : I v) :=
      EffectiveProxyOccupiedWordFibre (D:=D) (L-2) v x y hSort
    let μ (L : ℕ) := fun _ : Fin (L-2+2) => clockMeasure
    let ν (v : GraphVertex g) (L : ℕ) (w : Fin (L-2+3) → I v) :=
      effectiveLabelPathLifetimes w (fun x=>law x.val) (effectiveProxyFullRimLaw g v law)
    let W (v : GraphVertex g) (x y : I v) :=
      ∑ L∈S,∑ w : P v L x y,effectiveProxyPathCovariance (μ L) (ν v L w.val) t t
    let A (v : GraphVertex g) (x y : I v) :=
      ∑ L∈S,∑ w : P v L x y,effectiveProxySignedWordCut true d₀ d₁ d₂ (μ L) (ν v L w.val) t t
    let B (v : GraphVertex g) (x y : I v) :=
      ∑ L∈S,∑ w : P v L x y,effectiveProxySignedWordCut false d₀ d₁ d₂ (μ L) (ν v L w.val) t t
    let C (v : GraphVertex g) (x y : I v) :=
      ∑ L∈S,∑ w : P v L x y,effectiveProxySignedIndepOverlap (μ L) (ν v L w.val) t t
    (∑ v,effectiveOccupiedAbs (M v) (W v)) ≤
      (∑ v,effectiveOccupiedAbs (M v) (A v)) +
      (∑ v,effectiveOccupiedAbs (M v) (B v)) +
      (∑ v,effectiveOccupiedAbs (M v) (C v)) := by
  classical
  intro I M P μ ν W A B C
  have hEq (v : GraphVertex g) (x y : I v) : W v x y = A v x y+B v x y-C v x y := by
    unfold W A B C
    simp only [←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro L _
    apply sum_congr rfl
    intro w _
    exact effective_proxy_signed_word_head_split d₀ d₁ d₂ (μ L) (ν v L w.val) t t
  calc
    _ ≤ ∑ v,(effectiveOccupiedAbs (M v) (A v)+
        effectiveOccupiedAbs (M v) (B v)+effectiveOccupiedAbs (M v) (C v)) := by
      refine sum_le_sum fun v _ => ?_
      unfold effectiveOccupiedAbs
      simp only [←sum_add_distrib]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      rw [hEq]
      have H := (abs_sub (A v x y+B v x y) (C v x y)).trans
        (add_le_add_right (abs_add_le (A v x y) (B v x y)) _)
      have hM : 0 ≤ M v x y :=
        mul_nonneg hD.le (effective_physical_link_nonneg g v hD.le x y)
      exact (mul_le_mul_of_nonneg_left H hM).trans_eq (by ring)
    _ = _ := by simp only [sum_add_distrib]

#print axioms effective_proxy_signed_short_long_independent_norm
end
end JSP960.TrueFourCycle
