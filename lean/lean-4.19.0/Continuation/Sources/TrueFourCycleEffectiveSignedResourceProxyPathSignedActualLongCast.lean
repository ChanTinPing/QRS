module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedNativeLongFour
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedWholeInducedCorrection
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

/-- Convert the actual k+2-link roster to a displayed L-link roster.
This equality never changes the endpoint labels or the selected gates. -/
theorem effective_proxy_signed_actual_long_length_cast {I : Type*}
    [Fintype I] [DecidableEq I]
    (m : I → Measure ℝ) (r : I → I → Measure ℝ) (t s : ℝ) (x y : I)
    (d₀ d₁ d₂ : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    (∑ w : {w : Fin (L-2+3) → I // w 0 = x ∧ w (Fin.last (L-2+2)) = y},
      effectiveProxySignedWordCut false d₀ d₁ d₂
        (fun _ : Fin (L-2+2) => clockMeasure)
        (effectiveLabelPathLifetimes w.val m r) t s) =
    (∑ w : {w : Fin (L+1) → I // w 0 = x ∧ w (Fin.last L) = y},
      effectiveProxySignedWordCut false d₀ d₁ d₂
        (fun _ : Fin L => clockMeasure)
        (effectiveLabelPathLifetimes w.val m r) t s) := by
  classical
  generalize hk : L-2 = k
  have heq : L = k+2 := by omega
  subst L
  rfl

#print axioms effective_proxy_signed_actual_long_length_cast
end
end JSP960.TrueFourCycle
