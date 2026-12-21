module

public import TrueFourCycleEffectiveSignedResourceProxyPathTotalCutRectHead
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open scoped Classical BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]

/-- Native signed full-minus-fixed-head integral plus a positive
factorial tail controls the exact triangular retained operator.
The central term stays inside the same signed product before the
absolute occupied sum. The same theorem covers one and two clocks. -/
theorem effective_proxy_signed_integral_cut
    (μ : Measure X) (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (F : ℝ→EffectiveEucEnd I) (C : X→Matrix I I ℝ)
    (a b : X→ℝ) (t s : ℝ) (K o d : ℕ) (hK : 2*d+o≤K)
    (Z Ztail : ℝ)
    (hFull : ∀ u v,Integrable (fun z=>
      (effectiveArmTotal F false (a z) t*C z*(effectiveArmTotal F false (b z) s)ᵀ) u v) μ)
    (hI : ∀ p∈range d ×ˢ range d,∀ u v,Integrable (fun z=>
      (effectiveOperatorMatrix (orderedLinkDyson false (a z) F (fun _=>1) p.1 t)*
      C z*(effectiveOperatorMatrix (orderedLinkDyson false (b z) F (fun _=>1) p.2 s))ᵀ) u v) μ) :
    let Q (p : ℕ×ℕ) (z : X) :=
      effectiveOperatorMatrix (orderedLinkDyson false (a z) F (fun _=>1) p.1 t)*
      C z*(effectiveOperatorMatrix (orderedLinkDyson false (b z) F (fun _=>1) p.2 s))ᵀ
    let G (z : X) := effectiveArmTotal F false (a z) t*C z*(effectiveArmTotal F false (b z) s)ᵀ
    let H (z : X) := effectiveArmHead F false d (a z) t*C z*(effectiveArmHead F false d (b z) s)ᵀ
    effectiveOccupiedAbs M (effectiveEntryIntegral μ (fun z=>G z-H z))≤Z →
    effectiveOccupiedAbs M (effectiveEntryIntegral μ G-
      (∑ p∈effectiveProxyTotalLengthPairs K o,effectiveEntryIntegral μ (Q p)))≤Ztail →
    effectiveOccupiedAbs M
      (∑ p∈effectiveProxyTotalLengthPairs K o\(range d ×ˢ range d),
        effectiveEntryIntegral μ (Q p))≤Z+Ztail := by
  intro Q G H hSigned hTail
  have hHead := effective_proxy_rectangular_head_entry μ F F C a b t s d d hI
  have hDiff : effectiveEntryIntegral μ (fun z=>G z-H z)=
      effectiveEntryIntegral μ G-(∑ p∈range d ×ˢ range d,effectiveEntryIntegral μ (Q p)) := by
    change effectiveEntryIntegral μ H=∑ p∈range d ×ˢ range d,effectiveEntryIntegral μ (Q p) at hHead
    rw [←hHead]
    ext u v
    change (∫ z,G z u v-H z u v ∂μ)=(∫ z,G z u v ∂μ)-(∫ z,H z u v ∂μ)
    apply integral_sub (hFull u v)
    have hEach (z : X) : H z u v=∑ p∈range d ×ˢ range d,Q p z u v := by
      have hH (r : ℝ→EffectiveEucEnd I) (x y : ℝ) :
          effectiveArmHead r false d x y=
            ∑ p∈range d,effectiveOperatorMatrix (orderedLinkDyson false x r (fun _=>1) p y) := by
        unfold effectiveArmHead
        simp only [effective_ordered_evolution_at_start,effective_operator_matrix_sum]
      unfold H
      rw [hH,hH]
      have hA := congrArg (fun M : Matrix I I ℝ=>M u v)
        (effective_signed_rectangular_arms (range d) (range d)
          (fun p=>effectiveOperatorMatrix (orderedLinkDyson false (a z) F (fun _=>1) p t))
          (fun p=>effectiveOperatorMatrix (orderedLinkDyson false (b z) F (fun _=>1) p s)) (C z))
      simpa only [sum_product,Matrix.sum_apply,Q] using hA.symm
    simp_rw [hEach]
    exact integrable_finset_sum _ (fun p hp=>hI p hp u v)
  rw [hDiff] at hSigned
  exact (effective_proxy_total_cut_after_rectangular_head M hM
    (fun p=>effectiveEntryIntegral μ (Q p)) (effectiveEntryIntegral μ G) K o d hK).trans
    (add_le_add hSigned hTail)

#print axioms effective_proxy_signed_integral_cut
end
end JSP960.TrueFourCycle
