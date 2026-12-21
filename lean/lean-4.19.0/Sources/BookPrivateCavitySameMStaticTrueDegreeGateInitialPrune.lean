module

public import BookPrivateCavitySameMStaticTrueDegreeGateInitialTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Equal gate assignments on the first d+1 layers imply exactly the
same retained resources on the first d layers, including simultaneous
(and potentially correlated) pre-deletions. -/
theorem degree_gate_initial_prune_agrees (s : DegreeGateCoverChart) (T : Finset Offer)
    (hs : degreeGateTyped s T) {d j : ℕ} (hdj : d≤j)
    (S U : Finset Offer)
    (hS : S⊆(degreeGateLayers T s j).roster) (hU : U⊆(degreeGateLayers T s j).roster)
    (hAgree : ∀ t∈(degreeGateLayers T s (d+1)).roster,t∈S↔t∈U) :
    ∀ e∈(degreeGateLayers T s d).graph,
      e∈degreeGateFiltered (degreeGateLayers T s j).graph S ↔
      e∈degreeGateFiltered (degreeGateLayers T s j).graph U := by
  intro e he
  have hE : e∈(degreeGateLayers T s j).graph := (degree_gate_layers_extends s T hdj).sub e he
  simp only [degreeGateFiltered,List.mem_filter,decide_eq_true_eq,hE,true_and]
  constructor
  · intro h t ht htE
    have hC := degree_gate_layer_earliest s T hs he (hU ht) htE
    exact h t ((hAgree t hC).mpr ht) htE
  · intro h t ht htE
    have hC := degree_gate_layer_earliest s T hs he (hS ht) htE
    exact h t ((hAgree t hC).mp ht) htE

theorem degree_gate_initial_prune_restrict (s : DegreeGateCoverChart) (T : Finset Offer)
    (hs : degreeGateTyped s T) {d j : ℕ} (hdj : d≤j)
    (S : Finset Offer) (hS : S⊆(degreeGateLayers T s j).roster) :
    ∀ e∈(degreeGateLayers T s d).graph,
      e∈degreeGateFiltered (degreeGateLayers T s j).graph S ↔
      e∈degreeGateFiltered (degreeGateLayers T s j).graph
        (S∩(degreeGateLayers T s (d+1)).roster) := by
  apply degree_gate_initial_prune_agrees s T hs hdj S _ hS
    (Finset.inter_subset_left.trans hS)
  intro t ht
  simp [ht]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
