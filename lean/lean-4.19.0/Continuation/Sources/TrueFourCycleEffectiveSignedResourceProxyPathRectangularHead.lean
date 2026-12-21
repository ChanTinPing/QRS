module

public import TrueFourCycleEffectiveSignedResourceProxyPathKernelLengthHead
public import TrueFourCycleEffectiveSignedPrefixTwoArmOrdered
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open scoped BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]

/-- Expand the fixed-order head as an exact rectangular sum. No
absolute value is introduced; the retained support length head is
a separate triangular finite sum. -/
theorem effective_proxy_rectangular_head_entry
    (μ : Measure X) (F G : ℝ→EffectiveEucEnd I) (C : X→Matrix I I ℝ)
    (a b : X→ℝ) (t s : ℝ) (k l : ℕ) :
    let Q (p : ℕ×ℕ) (z : X) :=
      effectiveOperatorMatrix (orderedLinkDyson false (a z) F (fun _=>1) p.1 t) *
      C z*(effectiveOperatorMatrix (orderedLinkDyson false (b z) G (fun _=>1) p.2 s))ᵀ
    (∀ p∈range k ×ˢ range l,∀ u v,Integrable (fun z=>Q p z u v) μ) →
    effectiveEntryIntegral μ (fun z=>effectiveArmHead F false k (a z) t*
      C z*(effectiveArmHead G false l (b z) s)ᵀ) =
      ∑ p∈range k ×ˢ range l,effectiveEntryIntegral μ (Q p) := by
  intro Q hI
  have hHead (K : ℝ→EffectiveEucEnd I) (r : ℕ) (x y : ℝ) :
      effectiveArmHead K false r x y =
        ∑ p∈range r,effectiveOperatorMatrix (orderedLinkDyson false x K (fun _=>1) p y) := by
    unfold effectiveArmHead
    simp only [effective_ordered_evolution_at_start,effective_operator_matrix_sum]
  have hProd (z : X) : effectiveArmHead F false k (a z) t*C z*
      (effectiveArmHead G false l (b z) s)ᵀ=∑ p∈range k ×ˢ range l,Q p z := by
    rw [hHead,hHead,Finset.sum_product]
    exact (effective_signed_rectangular_arms (range k) (range l)
      (fun p=>effectiveOperatorMatrix (orderedLinkDyson false (a z) F (fun _=>1) p t))
      (fun q=>effectiveOperatorMatrix (orderedLinkDyson false (b z) G (fun _=>1) q s)) (C z)).symm
  ext u v
  change (∫ z,(effectiveArmHead F false k (a z) t*C z*
      (effectiveArmHead G false l (b z) s)ᵀ) u v ∂μ) =
    (∑ p∈range k ×ˢ range l,effectiveEntryIntegral μ (Q p)) u v
  simp_rw [hProd,Matrix.sum_apply]
  exact integral_finset_sum _ (fun p hp=>hI p hp u v)

#print axioms effective_proxy_rectangular_head_entry
end
end JSP960.TrueFourCycle
