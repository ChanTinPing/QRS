module

public import TrueFourCycleEffectiveSignedResourceProxyPathTrimPositiveMainWord
public import TrueFourCycleEffectiveSignedResourceProxyPathActualBareFullCharge
public import TrueFourCycleEffectiveSignedResourceProxyPathMissingRimPhysicalJoint
public import TrueFourCycleEffectiveSignedResourceProxyPathFullRimCalibrated
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Compare the actual host's deficit-free main word bill with its
ordinary positive closed walk. The host need not have any reference
random-graph distribution here. -/
theorem effective_proxy_trim_positive_main_physical
    {g : Graph} (u : GraphVertex g) {D U V κ : ℝ}
    (hD : 0<D) (hU : 0≤U) (hV : 0≤V) (hκ : 1≤κ)
    (L : ℕ) (hL : 0<L) (hκL : κ^(2*L+1:ℕ)≤2)
    (ht : effectiveLinkPhysicalTime D U∈Icc (0:ℝ) 1)
    (hs : effectiveLinkPhysicalTime D V∈Icc (0:ℝ) 1)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t)
    (R : ℝ) :
    let I := effectivePhysicalSpoke g u
    let B := effectivePhysicalLink g u D
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    let μ := fun _ : Fin L=>clockMeasure
    let f (w : Fin (L+1)→I) := effectiveProxyPositiveMainBill μ
      (effectiveLabelPathLifetimes w (fun i=>law i.val) (effectiveProxyFullRimLaw g u law)) t s
    (∑ x : I,∑ y : Fin L→I,(D*B ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) (Fin.last L)) x)*
        effectiveProxyStaticWordWeight B x y)≤R →
    (∑ x : I,∑ y : Fin L→I,(D*B ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) (Fin.last L)) x)*f (Fin.cons (α:=fun _ : Fin (L+1) => I) x y))≤
      (((L+1:ℕ):ℝ)*(2*(U+V+U*V))+(L:ℝ)*(2*min U V))*R := by
  classical
  intro I B t s μ f hR
  let C := ((L+1:ℕ):ℝ)*(2*(U+V+U*V))+(L:ℝ)*(2*min U V)
  have hMin := le_min hU hV
  have hUV := mul_nonneg hU hV
  have hC : 0≤C := by unfold C; positivity
  have hf (w : Fin (L+1)→I) : 0≤f w := by unfold f effectiveProxyPositiveMainBill effectiveProxyProbeProbability; positivity
  have hAbs : (∑ x : I,∑ y : Fin L→I,(D*B ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) (Fin.last L)) x)*f (Fin.cons (α:=fun _ : Fin (L+1) => I) x y)) =
      ∑ x : I,∑ y : Fin L→I,(D*B ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) (Fin.last L)) x)*|f (Fin.cons (α:=fun _ : Fin (L+1) => I) x y)| := by
    simp only [abs_of_nonneg (hf _)]
  rw [hAbs]
  refine effective_proxy_actual_bare_full_term_charge u hD L f C R hC ?_ ?_ hR
  · intro w
    rw [abs_of_nonneg (hf w)]
    exact effective_proxy_trim_positive_main_word hL _ hD hU hV hκ hκL ht hs
      (effective_proxy_full_rim_path_calibrated u hD hκ law hQ w)
  · intro w hw
    have H (k l : ℕ) (hkl : L≤k+l) :
        effectiveProxyProbeProbability μ
          (effectiveLabelPathLifetimes w (fun i=>law i.val) (effectiveProxyFullRimLaw g u law))
          k l t s=0 :=
      effective_proxy_missing_rim_physical_joint g u hD.ne' law μ
        ((iid_clock_coordinates_unit (I:=Fin L)).mono (fun _ h i=>(h i).1.le))
        t s k l hkl w hw
    unfold f effectiveProxyPositiveMainBill
    have h₁ (k : Fin (L+1)) := H k.val (L-k.val) (by omega)
    have h₂ (k : Fin L) := H (k.val+1) (k.rev.val+1) (by
      have hr := Fin.val_rev k
      have hk := k.isLt
      omega)
    exact (congrArg₂ (· + ·) (sum_eq_zero fun k _ => h₁ k)
      (sum_eq_zero fun k _ => h₂ k)).trans (add_zero _)

#print axioms effective_proxy_trim_positive_main_physical
end
end JSP960.TrueFourCycle
