module

public import TrueFourCycleEffectiveSignedResourceProxyPathIndependentUniformWord
public import TrueFourCycleEffectiveSignedResourceProxyPathActualBareFullCharge
public import TrueFourCycleEffectiveSignedResourceProxyPathMissingRimPhysicalIndependent
public import TrueFourCycleEffectiveSignedResourceProxyPathFullRimCalibrated
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Exact independent overlap bill on the literal occupied host.
An extra inverse D is paid per full word; no endpoint flattening
of a signed duplicate matrix is needed. -/
theorem effective_proxy_independent_uniform_physical
    {g : Graph} (u : GraphVertex g) {D U V κ : ℝ}
    (hD : 1≤D) (hU : 0≤U) (hV : 0≤V) (hκ : 1≤κ)
    (L : ℕ) (hκL : κ^(2*L+1:ℕ)≤2)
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
    let f (w : Fin (L+1)→I) := effectiveProxyIndepOverlapBill μ
      (effectiveLabelPathLifetimes w (fun i=>law i.val) (effectiveProxyFullRimLaw g u law)) t s
    (∑ x : I,∑ y : Fin L→I,(D*B ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) (Fin.last L)) x)*
        effectiveProxyStaticWordWeight B x y)≤R →
    (∑ x : I,∑ y : Fin L→I,(D*B ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) (Fin.last L)) x)*f (Fin.cons (α:=fun _ : Fin (L+1) => I) x y))≤
      (4*D⁻¹)*R := by
  classical
  intro I B t s μ f hR
  have hD₀ : 0<D := by linarith
  have hf (w : Fin (L+1)→I) : 0≤f w := by
    unfold f effectiveProxyIndepOverlapBill
    dsimp only
    exact sum_nonneg fun k _=>sum_nonneg fun l _=>by split <;> positivity
  have hAbs : (∑ x : I,∑ y : Fin L→I,(D*B ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) (Fin.last L)) x)*f (Fin.cons (α:=fun _ : Fin (L+1) => I) x y)) =
      ∑ x : I,∑ y : Fin L→I,(D*B ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) (Fin.last L)) x)*|f (Fin.cons (α:=fun _ : Fin (L+1) => I) x y)| := by
    simp only [abs_of_nonneg (hf _)]
  rw [hAbs]
  refine effective_proxy_actual_bare_full_term_charge u hD₀ L f (4*D⁻¹) R
    (by positivity) ?_ ?_ hR
  · intro w
    rw [abs_of_nonneg (hf w)]
    have H := effective_proxy_independent_uniform_word _ hD hU hV hκ hκL ht hs
      (effective_proxy_full_rim_path_calibrated u hD₀ hκ law hQ w)
    exact H.trans_eq (by rw [pow_succ];ring)
  · intro w hw
    exact effective_proxy_missing_rim_physical_independent g u hD₀.ne' law μ
      ((iid_clock_coordinates_unit (I:=Fin L)).mono (fun _ h i=>(h i).1.le))
      t s w hw

#print axioms effective_proxy_independent_uniform_physical
end
end JSP960.TrueFourCycle
