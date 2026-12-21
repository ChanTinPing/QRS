module

public import TrueFourCycleEffectiveSignedResourceProxyPathMixedSlotSum
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedRetainedTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators Topology
noncomputable section

/-- Whole literal mixed bills after the quantitative cone-tail split.
The two tetra bills are separate, so neither a chart for a three-link
path nor a passive-role trick can accidentally double-count a tetra. -/
theorem effective_proxy_mixed_slot_remainder (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ h : PrefixTrace (lowerCommonSteps n),
    traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
    ∀ t s : ℝ,t∈Set.Icc (0:ℝ) 1→s∈Set.Icc (0:ℝ) 1→
    let g := host (physicalCompleteGraph n) h
    let T := liveProposals (physicalCompleteOffers n) g
    let S := effectiveProxyMixedRetainedLengths n
    ∀ A C A₄ C₄ : ℝ,
    (∀ j : Fin 2,∀ L∈S,(∑ q : CutFace T,∑ i : Fin 3,
      |effectiveProxyActualActiveBranch n q.val i j h L t s|)≤A) →
    (∀ L∈S,(∑ q : CutFace T,∑ i : Fin 3,
      |effectiveProxyActualNeutralBranch n q.val i h L s|)≤C) →
    (∑ q : CutFace T,∑ i : Fin 3,|effectiveProxyMixedActiveTetra n q.val i h t s|)≤A₄ →
    (∑ q : CutFace T,∑ i : Fin 3,|effectiveProxyMixedNeutralTetra n q.val i h s|)≤C₄ →
    ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeΨ n q.val i h t s|)≤
      2*(S.card:ℝ)*A+(A₄+3*(n:ℝ)^(-B))) ∧
    ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeC n q.val i h s|)≤
      (S.card:ℝ)*C+(C₄+3*(n:ℝ)^(-B))) := by
  classical
  filter_upwards [effective_proxy_mixed_retained_tail B] with n hTail
  intro h hGood t s ht hs g T S A C A₄ C₄ hA hC hA₄ hC₄
  have hS : S⊆range (2*nativeTerminalDepth n+1) := filter_subset _ _
  obtain ⟨hE,hF⟩ := hTail h hGood t s ht hs
  have hSplit (X Y K : CutFace T→Fin 3→ℝ) (E G : ℝ)
      (hK : (∑ q,∑ i,|K q i|)≤E)
      (hG : (∑ q,∑ i,|X q i-(Y q i+K q i)|)≤G) :
      (∑ q,∑ i,|X q i-Y q i|)≤E+G := by
    calc
      _ ≤ ∑ q,∑ i,(|K q i|+|X q i-(Y q i+K q i)|) := by
        refine sum_le_sum fun q _=>sum_le_sum fun i _=>?_
        have H := abs_add_le (K q i) (X q i-(Y q i+K q i))
        rwa [show K q i+(X q i-(Y q i+K q i))=X q i-Y q i by ring] at H
      _ ≤ _ := by simp only [sum_add_distrib]; exact add_le_add hK hG
  exact effective_proxy_mixed_slot_sum n h S ht hs hGood hS A C _ _ hA hC
    (hSplit _ _ _ _ _ hA₄ hE) (hSplit _ _ _ _ _ hC₄ hF)

#print axioms effective_proxy_mixed_slot_remainder
end
end JSP960.TrueFourCycle
