module

public import TrueFourCycleIndependentOffFreshAncestryPaintedWord
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- State orientation only determines the child bit. The third-label
projection of an allowed ordinal path is the same in its edge-coded
and oriented reads. -/
theorem off_fresh_oriented_tops_eq_edge_tops
    (T : Finset Offer) (W : DegreeGateWord) :
    ∀ (e : ℕ×ℕ) (p : Option Offer),
    degreeGateAllowedWord T (degreeGateOrderedState e) p W →
    (degreeGateOrientedWords e W).map Prod.fst =
      (degreeGatePhysicalWordLabels (degreeGateOrderedState e) W).map Prod.fst := by
  induction W with
  | nil => intro e p _; rfl
  | cons z W ih =>
    intro e p h
    obtain ⟨_,_,hz,hz₀,hz₁,hTail⟩ := h
    let b := degreeGateOrientedLabel e z
    let q := degreeGateOrientedNext e b
    have hz' : z.2∈degreeGateFirstChildren (degreeGateOrderedState e) z.1 :=
      Finset.mem_erase.mpr ⟨hz₁,List.mem_toFinset.mpr hz₀⟩
    have hQ : degreeGateOrderedState q=z.2 := degree_gate_oriented_child_sound e z hz hz'
    change b.1 :: (degreeGateOrientedWords q W).map Prod.fst =
      (degreeGatePhysicalWordLabel (degreeGateOrderedState e) z).1 ::
        (degreeGatePhysicalWordLabels z.2 W).map Prod.fst
    rw [ih q (some z.1) (hQ.symm ▸ hTail),hQ]
    rfl

theorem off_fresh_actual_ancestry_oriented_top_word
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (T : Finset Offer) (hT : degreeGateTyped S T)
    (e : Edge) (he : e∈S.graph) :
    let O := (S.φ 0,S.φ 1)
    let W := degreeGateResourceAddress S hs e he
    (degreeGateAncestralBirths S hs e he).map (fun t => S.φ t.c) =
      (degreeGateOrientedWords O W).map Prod.fst := by
  intro O W
  have hAllowed := degree_gate_address_allowed S hs T hT e he
  exact (off_fresh_actual_ancestry_painted_top_word S hs e he).trans
    (off_fresh_oriented_tops_eq_edge_tops T W O none hAllowed).symm

#print axioms off_fresh_actual_ancestry_oriented_top_word
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
