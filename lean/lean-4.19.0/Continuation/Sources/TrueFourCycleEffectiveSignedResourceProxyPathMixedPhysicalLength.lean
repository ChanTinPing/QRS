module

public import TrueFourCycleEffectiveSignedResourceProxyPathMixedPhysicalWordBill
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedShortLongFold
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- One physical phase pair and length. Both fibre bounds are the
outputs of the literal active/neutral slot proofs; the gates below
are only the actual short-wheel and bare closed-walk budgets. -/
theorem effective_proxy_mixed_physical_length
    {g : Graph} {D U V κ : ℝ}
    (hD : 1≤D) (hU : 0≤U) (hV : 0≤V) (hκ : 1≤κ)
    (N k s : ℕ) (hκL : κ^(2*(k+2)+1:ℕ)≤2)
    (ht : effectiveLinkPhysicalTime D U∈Icc (0:ℝ) 1)
    (hs : effectiveLinkPhysicalTime D V∈Icc (0:ℝ) 1)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<N)
    (hVertex : (Fintype.card (GraphVertex g):ℝ)≤N)
    (Z C R B₀ : ℝ) (hC : 0≤C) (hR : 0≤R)
    (hShort : k+2<s→effectiveCountOccupiedWheels N k g≤B₀*D^(k+2))
    (hLong : s≤k+2→∀ u : GraphVertex g,
      (∑ x : effectivePhysicalSpoke g u,∑ z : Fin (k+2)→effectivePhysicalSpoke g u,
        (D*effectivePhysicalLink g u D ((Fin.cons (α:=fun _ : Fin (k+3)=>effectivePhysicalSpoke g u) x z) (Fin.last (k+2))) x)*
          effectiveProxyStaticWordWeight (effectivePhysicalLink g u D) x z)≤R) :
    let L := k+2
    let μ := fun _ : Fin L=>clockMeasure
    let t := effectiveLinkPhysicalTime D U
    let v := effectiveLinkPhysicalTime D V
    let F (u : GraphVertex g) (w : Fin (L+1)→effectivePhysicalSpoke g u) :=
      let ν := effectiveLabelPathLifetimes w (fun i=>law i.val) (effectiveProxyFullRimLaw g u law)
      effectiveProxyPositiveMainBill μ ν t v+effectiveProxyIndepOverlapBill μ ν t v
    let B := (((L+1:ℕ):ℝ)*(2*(U+V+U*V))+(L:ℝ)*(2*min U V)+4*D⁻¹)
    (Z≤C*(∑ u : GraphVertex g,∑ x : effectivePhysicalSpoke g u,
      ∑ y : effectivePhysicalSpoke g u,(D*effectivePhysicalLink g u D y x)*
        (∑ w : EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort,F u w.val))) →
    (Z≤C*(∑ u : GraphVertex g,∑ x : effectivePhysicalSpoke g u,
      ∑ z : Fin L→effectivePhysicalSpoke g u,
      (D*effectivePhysicalLink g u D ((Fin.cons (α:=fun _ : Fin (k+3)=>effectivePhysicalSpoke g u) x z) (Fin.last L)) x)*F u (Fin.cons (α:=fun _ : Fin (k+3)=>effectivePhysicalSpoke g u) x z))) →
    Z≤C*(B*(if L<s then B₀ else N*R)) := by
  classical
  intro L μ t v F B hi hf
  have hD₀ : 0<D := by linarith
  have hB : 0≤B := by
    unfold B
    have := le_min hU hV
    positivity
  have hWord (u : GraphVertex g) (w : Fin (L+1)→effectivePhysicalSpoke g u) :=
    effective_proxy_mixed_physical_word_bill u hD hU hV hκ L (by dsimp [L];omega)
      hκL ht hs law hQ w
  exact effective_proxy_mixed_short_long_fold hD₀ N k s hSort hBound F Z C B R B₀
    hC hB (fun u w=>(hWord u w).1) (fun u w=>(hWord u w).2)
    hShort hLong hVertex hR hi hf

#print axioms effective_proxy_mixed_physical_length
end
end JSP960.TrueFourCycle
