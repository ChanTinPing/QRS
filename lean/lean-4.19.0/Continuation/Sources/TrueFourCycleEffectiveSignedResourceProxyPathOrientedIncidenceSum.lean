module

public import TrueFourCycleEffectiveSignedResourceProxyPathOrientedIncidenceInjection
public import TrueFourCycleEffectiveMixedNativeSpokeFaceJoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- The true incidence sum is paid by the corresponding occupied
ordered endpoint sum once per role convention (active/neutral,
each with its explicitly fixed choice of opposite root). -/
theorem effective_proxy_oriented_incidence_fold
    {X : Type*} [Fintype X]
    (g : Graph) {D : ℝ} (hD : 0<D) (T : X→Offer) (e f : X→CutEdge g)
    (c anchor : X→Edge) (passive : Bool)
    (hT : ∀ x,Eligible g (T x))
    (he : ∀ x,(e x).val∈faceEdges (T x)) (hf : ∀ x,(f x).val∈faceEdges (T x))
    (hNe : ∀ x,(e x).val≠(f x).val)
    (hc : ∀ x,c x∈faceEdges (T x))
    (hc' : ∀ x,c x≠(e x).val ∧ c x≠(f x).val)
    (hRole : ∀ x,anchor x=(if passive then c x else (e x).val))
    (hInj : Function.Injective (fun x=>(T x,anchor x)))
    (F : ∀ u : GraphVertex g, Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ)
    (z : X→ℝ)
    (hComp : ∀ x (u : GraphVertex g) (a b : effectivePhysicalSpoke g u),
      a.val=e x→b.val=f x→effectivePhysicalLink g u D a b=D⁻¹→|z x|≤|F u a b|) :
    (∑ x,|z x|)≤∑ u : GraphVertex g,
      effectiveOccupiedAbs (fun a b=>D*effectivePhysicalLink g u D a b) (F u) := by
  classical
  obtain ⟨ι,h₀,h₁⟩ := effective_proxy_oriented_incidence_injection g D T e f c anchor passive
    hT he hf hNe hc hc' hRole hInj
  let A (p : EffectiveProxyOrientedStarPair g) :=
    (D*effectivePhysicalLink g p.1 D p.2.1 p.2.2)*|F p.1 p.2.1 p.2.2|
  have hA (p : EffectiveProxyOrientedStarPair g) : 0≤A p :=
    mul_nonneg (mul_nonneg hD.le (effective_physical_link_nonneg g p.1 hD.le p.2.1 p.2.2))
      (abs_nonneg _)
  have hTerm (x : X) : |z x|≤A (ι x) := by
    have H := hComp x _ _ _ (h₀ x).1 (h₀ x).2 (h₁ x)
    unfold A
    rw [h₁ x,mul_inv_cancel₀ hD.ne',one_mul]
    exact H
  calc
    _ ≤ ∑ x,A (ι x) := sum_le_sum (fun x _=>hTerm x)
    _ = ∑ p∈univ.map ι,A p := (sum_map (s:=(univ : Finset X)) ι A).symm
    _ ≤ ∑ p : EffectiveProxyOrientedStarPair g,A p :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _=>hA p)
    _ = _ := by
      unfold A effectiveOccupiedAbs
      simp only [Fintype.sum_sigma,Fintype.sum_prod_type]

#print axioms effective_proxy_oriented_incidence_fold
end
end JSP960.TrueFourCycle
