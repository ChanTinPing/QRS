module

public import TrueFourCycleEffectiveOccupiedLiveOfferSum
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Matrix JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 1500000 in
/-- The active and neutral source use two possibly distinct occupied corners.
The neutral rotation is not forced to preserve the active center. -/
theorem effective_two_role_sources_occupied_bound (g : Graph) (T : Finset Offer)
    (hT : ∀ t∈T,Eligible g t) (hs : ∀ e∈g.toFinset,e.1<e.2)
    (root : (t : ↥T)→Fin 3→{e // e∈faceEdges t.1})
    (hRoot : ∀ t,Function.Injective (root t)) (σ : Equiv.Perm (Fin 3)) :
    ∃ A B : (↥T)→EffectiveOccupiedLinkCells g,
      Function.Injective A ∧ Function.Injective B ∧
      (∀ t, ((A t).2.1.1).1.1=(root t 0).1 ∧ ((A t).2.1.2).1.1=(root t 1).1 ∧
        edge (offEndpoint (A t).1.1 ((A t).2.1.1).1.1)
          (offEndpoint (A t).1.1 ((A t).2.1.2).1.1)=(root t 2).1) ∧
      (∀ t, ((B t).2.1.1).1.1=(root t (σ 0)).1 ∧ ((B t).2.1.2).1.1=(root t (σ 1)).1 ∧
        edge (offEndpoint (B t).1.1 ((B t).2.1.1).1.1)
          (offEndpoint (B t).1.1 ((B t).2.1.2).1.1)=(root t (σ 2)).1) ∧
      ∀ (h Q : ℝ),0<h → 0≤Q →
      ∀ f g' : ∀ u : GraphVertex g,Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ,
      ∀ b : (↥T)→ℝ, (∀ t,|b t|≤2*Q) →
        (∑ t : ↥T,|f (A t).1 (A t).2.1.1 (A t).2.1.2+
          b t*g' (B t).1 (B t).2.1.1 (B t).2.1.2|) ≤
          (∑ u : GraphVertex g,effectiveOccupiedAbs (fun x y=>h*effectivePhysicalLink g u h x y) (f u))+
          2*Q*(∑ u : GraphVertex g,effectiveOccupiedAbs (fun x y=>h*effectivePhysicalLink g u h x y) (g' u)) := by
  obtain ⟨A,hA,hAct,hAF⟩ := effective_live_offers_occupied_reindex g T hT hs root hRoot
  obtain ⟨B,hB,hNeu,hBF⟩ := effective_live_offers_occupied_reindex g T hT hs
    (fun t=>root t ∘ σ) (fun t=>(hRoot t).comp σ.injective)
  refine ⟨A,B,hA,hB,hAct,hNeu,?_⟩
  intro h Q hh hQ f g' b hb
  calc
    _ ≤ ∑ t : ↥T,(|f (A t).1 (A t).2.1.1 (A t).2.1.2|+
          2*Q*|g' (B t).1 (B t).2.1.1 (B t).2.1.2|) := by
      apply Finset.sum_le_sum
      intro t _
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb t) (abs_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      exact add_le_add (hAF h hh f) (mul_le_mul_of_nonneg_left (hBF h hh g') (by positivity))

#print axioms effective_two_role_sources_occupied_bound
end
end JSP960.TrueFourCycle

