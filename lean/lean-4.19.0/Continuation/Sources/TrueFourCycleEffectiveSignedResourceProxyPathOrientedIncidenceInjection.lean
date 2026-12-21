module

public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedPairInverse
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical
noncomputable section

/-- A full oriented star pair roster, with ordered active roots.
The occupied mask remains a predicate on this type. -/
abbrev EffectiveProxyOrientedStarPair (g : Graph) :=
  Σ u : GraphVertex g,effectivePhysicalSpoke g u × effectivePhysicalSpoke g u

/-- The active or the complementary distinguished role may be used
to index the source. For each such mode the true incidence set maps
injectively into occupied oriented star pairs. In particular an
independent factor three is not needed after this reindex. -/
theorem effective_proxy_oriented_incidence_injection {X : Type*}
    (g : Graph) (D : ℝ) (T : X→Offer) (e f : X→CutEdge g)
    (c anchor : X→Edge) (passive : Bool)
    (hT : ∀ x,Eligible g (T x))
    (he : ∀ x,(e x).val∈faceEdges (T x)) (hf : ∀ x,(f x).val∈faceEdges (T x))
    (hNe : ∀ x,(e x).val≠(f x).val)
    (hc : ∀ x,c x∈faceEdges (T x))
    (hc' : ∀ x,c x≠(e x).val ∧ c x≠(f x).val)
    (hRole : ∀ x,anchor x=(if passive then c x else (e x).val))
    (hInj : Function.Injective (fun x=>(T x,anchor x))) :
    ∃ ι : X↪EffectiveProxyOrientedStarPair g,
      (∀ x,(ι x).2.1.val=e x ∧ (ι x).2.2.val=f x) ∧
      ∀ x,effectivePhysicalLink g (ι x).1 D (ι x).2.1 (ι x).2.2=D⁻¹ := by
  classical
  choose z a b ha hb hMask hClose using fun x=>
    effective_proxy_oriented_face_pair_is_occupied g (T x) (hT x)
      (e x) (f x) (he x) (hf x) (hNe x) D
  clear hClose
  let ι : X→EffectiveProxyOrientedStarPair g := fun x=>⟨z x,(a x,b x)⟩
  have H : Function.Injective ι := by
    intro x y h
    have hE : e x=e y := by
      have h' := congrArg (fun d : EffectiveProxyOrientedStarPair g=>d.2.1.val) h
      simpa only [ι,ha] using h'
    have hF : f x=f y := by
      have h' := congrArg (fun d : EffectiveProxyOrientedStarPair g=>d.2.2.val) h
      simpa only [ι,hb] using h'
    have H1 : (e x).val∈faceEdges (T y) := by rw [hE];exact he y
    have H2 : (f x).val∈faceEdges (T y) := by rw [hF];exact hf y
    have H3 : c y≠(e x).val ∧ c y≠(f x).val := by rw [hE,hF];exact hc' y
    obtain ⟨ht,hcc⟩:=effective_proxy_ordered_face_pair_reconstruct
      (he x) (hf x) H1 H2 (hNe x) (hc x) (hc y) (hc' x) H3
    apply hInj
    change (T x,anchor x)=(T y,anchor y)
    rw [ht,hRole x,hRole y,hE,hcc]
  exact ⟨⟨ι,H⟩,fun x=>⟨ha x,hb x⟩,hMask⟩

#print axioms effective_proxy_oriented_incidence_injection
end
end JSP960.TrueFourCycle
