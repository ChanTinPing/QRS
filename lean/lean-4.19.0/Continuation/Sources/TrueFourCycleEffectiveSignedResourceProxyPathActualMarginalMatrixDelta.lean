module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualPrivateRowCap
public import TrueFourCycleEffectiveSignedResourceProxyPathActualTerminalGradientPairing
public import TrueFourCycleEffectiveProxyCenteredRowBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter Matrix MeasureTheory
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology Matrix
noncomputable section

/-- Literal full-vertex conditional matrix difference. Both fields are
zero outside live prefix edges, so padding by zero does not change a
norm or introduce tagged copies of absent edges. -/
theorem effective_proxy_actual_marginal_matrix_delta
    (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) (base : Offer)
    (τ : RawProxyFace n h)
    (K : C(ClockWindow,(RawProxyEdge n h×RawProxyFace n h)→ℝ))
    (hK : Tendsto (rawProxyRefCatalog n h).depthMap atTop (𝓝 K)) :
    (effectiveProxyActualConditionalMatrix n h : Matrix (Fin n) (Fin n) ℝ) -
      (nativePrefixGradientField n (rawProxyHost n h) base : Matrix (Fin n) (Fin n) ℝ) =
      effectiveProxyLiveScalarMatrix (rawProxyHost n h) (nativeProxyConditionalDelta n h K) := by
  classical
  let g := rawProxyHost n h
  have hAlias := effective_proxy_canonical_private_is_native_gradient_field g base τ K hK
  ext u v
  change effectiveProxyActualConditionalMatrix n h u v - nativePrefixGradientField n g base u v =
    effectiveProxyLiveScalarMatrix g (nativeProxyConditionalDelta n h K) u v
  rw [hAlias u v]
  by_cases H : u≠v ∧ canonicalEdge u.val v.val∈rawProxyHost n h
  · simp only [g,effectiveProxyLiveScalarMatrix,dite_eq_left H]
    unfold effectiveProxyActualConditionalMatrix nativeProxyConditionalDelta
    have hne := H.1
    simp only [ne_eq,hne,not_false_eq_true,true_and]
    rfl
  · simp only [g,effectiveProxyLiveScalarMatrix,dite_eq_right H]
    rw [sub_zero]
    by_cases huv : u=v
    · unfold effectiveProxyActualConditionalMatrix mean
      simp [huv,pind]
    · have he : canonicalEdge u.val v.val∉g := fun he=>H ⟨huv,he⟩
      simp only [effectiveProxyActualConditionalMatrix,ne_eq,huv,not_false_eq_true,true_and]
      exact effective_proxy_conditional_edge_absent h _ he

#print axioms effective_proxy_actual_marginal_matrix_delta
end
end JSP960.TrueFourCycle
