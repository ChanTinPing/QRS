module

public import TrueFourCycleEffectiveSignedResourceProxyPathInducedPositiveEndpointFold
public import TrueFourCycleEffectiveSignedResourceProxyPathIndependentUniformPhysical
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedShortLongFold
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory Matrix
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 640000 in
/-- Whole occupied independent-overlap removal at one retained length.
An explicitly saved factor D⁻¹ remains even after taking the absolute
values and counting the actual short or long physical chart. -/
theorem effective_proxy_signed_independent_length
    {g : Graph} {D U V κ : ℝ}
    (hD : 1≤D) (hU : 0≤U) (hV : 0≤V) (hκ : 1≤κ)
    (N k s : ℕ) (hκL : κ^(2*(k+2)+1:ℕ)≤2)
    (ht : effectiveLinkPhysicalTime D U∈Set.Icc (0:ℝ) 1)
    (hs : effectiveLinkPhysicalTime D V∈Set.Icc (0:ℝ) 1)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hQ : ∀ e t,t∈Set.Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<N)
    (hVertex : (Fintype.card (GraphVertex g):ℝ)≤N)
    (R B : ℝ) (hR : 0≤R)
    (hShort : k+2<s→effectiveCountOccupiedWheels N k g≤B*D^(k+2))
    (hLong : s≤k+2→∀ u : GraphVertex g,
      (∑ x : effectivePhysicalSpoke g u,∑ z : Fin (k+2)→effectivePhysicalSpoke g u,
        (D*effectivePhysicalLink g u D ((Fin.cons (α:=fun _ : Fin (k+3)=>effectivePhysicalSpoke g u) x z) (Fin.last (k+2))) x)*
          effectiveProxyStaticWordWeight (effectivePhysicalLink g u D) x z)≤R) :
    let L := k+2
    let μ := fun _ : Fin L=>clockMeasure
    let t := effectiveLinkPhysicalTime D U
    let v := effectiveLinkPhysicalTime D V
    let ν (u : GraphVertex g) (w : Fin (L+1)→effectivePhysicalSpoke g u) :=
      effectiveLabelPathLifetimes w (fun i=>law i.val) (effectiveProxyFullRimLaw g u law)
    let F (u : GraphVertex g) (x y : effectivePhysicalSpoke g u) :=
      ∑ w : EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort,
        effectiveProxySignedIndepOverlap μ (ν u w.val) t v
    (∑ u : GraphVertex g,effectiveOccupiedAbs
      (fun a b=>D*effectivePhysicalLink g u D a b) (F u))≤
      (4*D⁻¹)*(if L<s then B else N*R) := by
  classical
  intro L μ t v ν F
  have hD₀ : 0<D := by linarith
  let W (u : GraphVertex g) (w : Fin (L+1)→effectivePhysicalSpoke g u) :=
    effectiveProxyIndepOverlapBill μ (ν u w) t v
  have hW₀ (u : GraphVertex g) (w : Fin (L+1)→effectivePhysicalSpoke g u) : 0≤W u w := by
    unfold W effectiveProxyIndepOverlapBill
    dsimp only
    exact sum_nonneg fun p _=>sum_nonneg fun q _=>by split <;> positivity
  have hF (u : GraphVertex g) (w : Fin (L+1)→effectivePhysicalSpoke g u) : |W u w|≤(4*D⁻¹)*(D⁻¹)^L := by
    rw [abs_of_nonneg (hW₀ u w)]
    have H := effective_proxy_independent_uniform_word (ν u w) hD hU hV hκ hκL ht hs
      (effective_proxy_full_rim_path_calibrated u hD₀ hκ law hQ w)
    exact H.trans_eq (by rw [pow_succ];ring)
  have hZero (u : GraphVertex g) (w : Fin (L+1)→effectivePhysicalSpoke g u)
      (hMissing : ∃ j : Fin L,effectivePhysicalLink g u D (w j.castSucc) (w j.succ)=0) :
      W u w=0 :=
    effective_proxy_missing_rim_physical_independent g u hD₀.ne' law μ
      ((iid_clock_coordinates_unit (I:=Fin L)).mono (fun _ h i=>(h i).1.le))
      t v w hMissing
  let Z := ∑ u : GraphVertex g,∑ x : effectivePhysicalSpoke g u,∑ y : effectivePhysicalSpoke g u,
    (D*effectivePhysicalLink g u D y x)*(∑ w : EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort,W u w.val)
  have hZ : (∑ u : GraphVertex g,effectiveOccupiedAbs
      (fun a b=>D*effectivePhysicalLink g u D a b) (F u))≤Z := by
    unfold Z effectiveOccupiedAbs
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    dsimp only
    rw [effective_physical_link_symmetric g u D x y]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hD₀.le (effective_physical_link_nonneg g u hD₀.le _ _))
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _=>
      effective_proxy_indep_overlap_abs μ (ν u w.val) t v)
  have hAll : Z≤∑ u : GraphVertex g,∑ x : effectivePhysicalSpoke g u,∑ z : Fin L→effectivePhysicalSpoke g u,
    (D*effectivePhysicalLink g u D ((Fin.cons (α:=fun _ : Fin (k+3)=>effectivePhysicalSpoke g u) x z) (Fin.last L)) x)*W u (Fin.cons (α:=fun _ : Fin (k+3)=>effectivePhysicalSpoke g u) x z) :=
    sum_le_sum fun u _=>effective_proxy_induced_positive_endpoint_fold hD₀ u k hSort (W u) (hW₀ u)
  apply hZ.trans
  have H := effective_proxy_mixed_short_long_fold hD₀ N k s hSort hBound W Z 1 (4*D⁻¹) R B
    (by norm_num) (by positivity) hF hZero hShort hLong hVertex hR
    (by rw [one_mul]) (by simpa only [one_mul] using hAll)
  simpa only [one_mul] using H

#print axioms effective_proxy_signed_independent_length
end
end JSP960.TrueFourCycle
