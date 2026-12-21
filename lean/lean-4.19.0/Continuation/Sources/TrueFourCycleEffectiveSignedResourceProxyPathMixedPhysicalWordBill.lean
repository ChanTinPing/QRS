module

public import TrueFourCycleEffectiveSignedResourceProxyPathTrimPositiveMainPhysical
public import TrueFourCycleEffectiveSignedResourceProxyPathIndependentUniformPhysical
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Fixed-word positive bill, with zeros on actual missing links.
This is pointwise, so it prices the short induced fibres as well. -/
theorem effective_proxy_mixed_physical_word_bill
    {g : Graph} (u : GraphVertex g) {D U V κ : ℝ}
    (hD : 1≤D) (hU : 0≤U) (hV : 0≤V) (hκ : 1≤κ)
    (L : ℕ) (hL : 0<L) (hκL : κ^(2*L+1:ℕ)≤2)
    (ht : effectiveLinkPhysicalTime D U∈Icc (0:ℝ) 1)
    (hs : effectiveLinkPhysicalTime D V∈Icc (0:ℝ) 1)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t)
    (w : Fin (L+1)→effectivePhysicalSpoke g u) :
    let μ := fun _ : Fin L=>clockMeasure
    let ν := effectiveLabelPathLifetimes w (fun i=>law i.val) (effectiveProxyFullRimLaw g u law)
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    let F := effectiveProxyPositiveMainBill μ ν t s+effectiveProxyIndepOverlapBill μ ν t s
    (|F|≤(((L+1:ℕ):ℝ)*(2*(U+V+U*V))+(L:ℝ)*(2*min U V)+4*D⁻¹)*(D⁻¹)^L) ∧
    ((∃ j : Fin L,effectivePhysicalLink g u D (w j.castSucc) (w j.succ)=0)→F=0) := by
  classical
  intro μ ν t s F
  have hD₀ : 0<D := by linarith
  have hν := effective_proxy_full_rim_path_calibrated u hD₀ hκ law hQ w
  have hF₀ : 0≤F := by
    unfold F effectiveProxyPositiveMainBill effectiveProxyIndepOverlapBill
    apply add_nonneg
    · unfold effectiveProxyProbeProbability
      positivity
    · dsimp only
      exact sum_nonneg fun i _=>sum_nonneg fun j _=>by split <;> positivity
  constructor
  · rw [abs_of_nonneg hF₀]
    have hj := effective_proxy_trim_positive_main_word hL ν hD₀ hU hV hκ hκL ht hs hν
    have hi := effective_proxy_independent_uniform_word ν hD hU hV hκ hκL ht hs hν
    exact (add_le_add hj hi).trans_eq (by rw [pow_succ];ring)
  · intro hw
    have hClk := (iid_clock_coordinates_unit (I:=Fin L)).mono (fun _ h i=>(h i).1.le)
    have H (k l : ℕ) (hkl : L≤k+l) :
        effectiveProxyProbeProbability μ ν k l t s=0 :=
      effective_proxy_missing_rim_physical_joint g u hD₀.ne' law μ hClk t s k l hkl w hw
    have h₁ (k : Fin (L+1)) := H k.val (L-k.val) (by omega)
    have h₂ (k : Fin L) := H (k.val+1) (k.rev.val+1) (by
      have hr := Fin.val_rev k
      have hk := k.isLt
      omega)
    have hI := effective_proxy_missing_rim_physical_independent g u hD₀.ne' law μ hClk t s w hw
    unfold F effectiveProxyPositiveMainBill
    simp only [h₁,h₂,sum_const_zero,zero_add]
    exact hI

#print axioms effective_proxy_mixed_physical_word_bill
end
end JSP960.TrueFourCycle
