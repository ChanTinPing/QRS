module

public import CriticalQueryTrueResidualForestActualEditOutside
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {Ω α β Q X : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype Q]
  [DecidableEq α] [DecidableEq β] [DecidableEq X]

omit [Fintype β] in
/-- Local odds for the two realizations of the very same physical exterior;
no comparison between two separately selected holes. -/
theorem forest_common_physical_exterior_clip
    (P : FiniteLaw Ω) (F : Ω→α) (ext : α→α→Ω→β) (q : FiniteLaw α)
    (x y : α) (z : β) (c Z o p D : ℝ) (hc : 0<c) (hZ : 0<Z) (ho : 0<o)
    (hUniform : ∀ ω,P.mass ω=c)
    (R : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj] (B : SimpleGraph Q)
    (e : Q→X) (he : ForestExactAssign R G B e)
    (t₁ t₂ : ForestShape) (S₁ : SimpleGraph (ForestPosition t₁⊕Q)) (S₂ : SimpleGraph (ForestPosition t₂⊕Q))
    (hA₁ : ∀ i j,S₁.Adj (.inl i) (.inl j) ↔ (forestShapeGraph t₁).Adj i j)
    (hA₂ : ∀ i j,S₂.Adj (.inl i) (.inl j) ↔ (forestShapeGraph t₂).Adj i j)
    (hB₁ : ∀ i j,S₁.Adj (.inr i) (.inr j) ↔ B.Adj i j)
    (hB₂ : ∀ i j,S₂.Adj (.inr i) (.inr j) ↔ B.Adj i j)
    (hNo₁ : ∀ i j,¬S₁.Adj (.inl i) (.inr j)) (hNo₂ : ∀ i j,¬S₂.Adj (.inl i) (.inr j))
    (hqx : q.mass x=Z*o^t₁.edges) (hqy : q.mass y=Z*o^t₂.edges)
    (fib₁ : {ω : Ω // F ω=x∧ext x y ω=z} ≃
      { f : ForestPosition t₁⊕Q→X // ForestExactAssign R G S₁ f ∧ ∀ j,f (.inr j)=e j })
    (fib₂ : {ω : Ω // F ω=y∧ext y x ω=z} ≃
      { f : ForestPosition t₂⊕Q→X // ForestExactAssign R G S₂ f ∧ ∀ j,f (.inr j)=e j })
    (hedge : |(t₂.edges:ℝ)-t₁.edges|≤1)
    (EH₁ EH₂ EC₁ EC₂ : ℝ)
    (hD : 0<D) (hp : p<1) (hmass : t₂.mass=t₁.mass)
    (H : Finset X) (hH : H=residualClosedHole G R (univ.image e))
    (hN : 0<(H.card:ℝ))
    (hL₁ : 0<((forestLabelings H G t₁ none).card:ℝ))
    (hL₂ : 0<((forestLabelings H G t₂ none).card:ℝ))
    (hHom₁ : |Real.log (((forestLabelings H G t₁ none).card:ℝ)/forestWholeScale (H.card:ℝ) D t₁)|≤EH₁)
    (hHom₂ : |Real.log (((forestLabelings H G t₂ none).card:ℝ)/forestWholeScale (H.card:ℝ) D t₂)|≤EH₂)
    (hEC₁ : EC₁≤1/2) (hEC₂ : EC₂≤1/2)
    (hChord₁ : |forestInducedCount H G t₁ none ∅/((forestLabelings H G t₁ none).card:ℝ)/
      (1-p)^(forestChordPairs t₁).card-1|≤EC₁)
    (hChord₂ : |forestInducedCount H G t₂ none ∅/((forestLabelings H G t₂ none).card:ℝ)/
      (1-p)^(forestChordPairs t₂).card-1|≤EC₂) :
    forestExteriorClippedLog P F ext q x y z≤
      (|Real.log ((D/(H.card:ℝ))/(1-p)/o)|+EH₁+EH₂+2*(EC₁+EC₂))^2 := by
  classical
  subst H
  obtain ⟨hi1,hi2,hlocal⟩ := forest_actual_local_shape_log_odds _ G t₁ t₂ D p o EH₁ EH₂ EC₁ EC₂
    hN hD hp ho hmass hL₁ hL₂ hHom₁ hHom₂ hEC₁ hEC₂ hChord₁ hChord₂
  have h1 := forest_uniform_exterior_physical_weight P F ext q x y z c Z o hUniform hZ ho
    R G t₁ S₁ B hA₁ hB₁ hNo₁ e he hqx fib₁
  have h2 := forest_uniform_exterior_physical_weight P F ext q y x z c Z o hUniform hZ ho
    R G t₂ S₂ B hA₂ hB₂ hNo₂ e he hqy fib₂
  unfold forestExteriorClippedLog
  refine (forest_one_edit_clip _ _ (c/Z) _ _ o p _ D (EH₁+EH₂+2*(EC₁+EC₂)) t₁.edges t₂.edges
    (div_pos hc hZ) hi1 hi2 ho h1 h2 hedge hlocal).trans_eq ?_
  ring

end
end JSP960.CriticalQuery.Predictable

