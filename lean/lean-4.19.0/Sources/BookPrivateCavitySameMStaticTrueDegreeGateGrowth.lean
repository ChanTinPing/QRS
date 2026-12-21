module

public import BookPrivateCavitySameMStaticTrueDegreeGateSynchronized
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_ensure_graph_growth (s : DegreeGateCoverChart) (e : Edge) (t : Offer) :
    (degreeGateEnsure s e t).graph.length≤s.graph.length+2 := by
  have hKeep : s.graph.length≤s.graph.length+2 := by omega
  unfold degreeGateEnsure
  split
  · split
    · split
      · change s.graph.length+1+1≤s.graph.length+2
        omega
      · exact hKeep
    · exact hKeep
  · exact hKeep

theorem degree_gate_ensure_defect_growth (s : DegreeGateCoverChart) (e : Edge) (t : Offer)
    (hs : s.roster.card≤s.graph.length) :
    (degreeGateEnsure s e t).roster.card≤(degreeGateEnsure s e t).graph.length := by
  unfold degreeGateEnsure
  split
  · split
    · split
      · rename_i he hType hMiss
        change (insert (degreeGateSyntheticOffer s e he) s.roster).card≤s.graph.length+1+1
        have h := card_insert_le (s:=s.roster) (a:=degreeGateSyntheticOffer s e he)
        omega
      · exact hs
    · exact hs
  · exact hs

theorem degree_gate_fill_graph_growth (A : List (Edge×Offer)) (s : DegreeGateCoverChart) :
    (degreeGateFill A s).graph.length≤s.graph.length+2*A.length := by
  induction A generalizing s with
  | nil => simp [degreeGateFill]
  | cons t A ih =>
    change (degreeGateFill A (degreeGateEnsure s t.1 t.2)).graph.length≤_
    have h := ih (degreeGateEnsure s t.1 t.2)
    have h' := degree_gate_ensure_graph_growth s t.1 t.2
    simp only [List.length_cons]
    omega

theorem degree_gate_fill_defect_growth (A : List (Edge×Offer)) (s : DegreeGateCoverChart)
    (hs : s.roster.card≤s.graph.length) :
    (degreeGateFill A s).roster.card≤(degreeGateFill A s).graph.length := by
  induction A generalizing s with
  | nil => exact hs
  | cons t A ih => exact ih _ (degree_gate_ensure_defect_growth s t.1 t.2 hs)

theorem degree_gate_layer_graph_growth (T : Finset Offer) (s : DegreeGateCoverChart) :
    (degreeGateLayer T s).graph.length≤s.graph.length*(1+2*T.card) := by
  have hL (B : List Edge) : (B.flatMap fun e=>T.toList.map fun t=>(e,t)).length=B.length*T.card := by
    induction B with
    | nil => simp
    | cons e B ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  have h := degree_gate_fill_graph_growth (s.graph.flatMap fun e=>T.toList.map fun t=>(e,t)) s
  trans s.graph.length+2*(s.graph.length*T.card)
  · simpa [degreeGateLayer,hL] using h
  · exact le_of_eq (by ring)

theorem degree_gate_layers_roster_growth (T : Finset Offer) (s : DegreeGateCoverChart)
    (hs : s.roster.card≤s.graph.length) (k : ℕ) :
    (degreeGateLayers T s k).roster.card≤(degreeGateLayers T s k).graph.length ∧
    (degreeGateLayers T s k).graph.length≤s.graph.length*(1+2*T.card)^k := by
  induction k with
  | zero => exact ⟨hs,by simp [degreeGateLayers]⟩
  | succ k ih =>
    refine ⟨degree_gate_fill_defect_growth _ _ ih.1,?_⟩
    have h := degree_gate_layer_graph_growth T (degreeGateLayers T s k)
    exact h.trans ((Nat.mul_le_mul_right _ ih.2).trans_eq (by rw [pow_succ]; ring))
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
