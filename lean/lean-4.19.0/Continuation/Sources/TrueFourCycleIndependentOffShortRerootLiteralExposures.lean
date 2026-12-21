module

public import TrueFourCycleIndependentOffShortRerootFormalExposure
public import TrueFourCycleIndependentOffShortRerootActualPair
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- The two full exposing resources have the same literal endpoint
edges as their two rerooted resources. If the children coincide, both
addresses still begin at that same child; if later physical types
diverge, this identity continues to hold for each completed word. -/
theorem off_short_reroot_literal_exposed_edges (e : Edge) (D : OffShortRawParts) :
    let f := degreeGateWordEnd e D.earlier
    degreeGateWordEnd e D.leftWord = degreeGateWordEnd f ((D.terminal,D.leftStart)::D.left) ∧
      degreeGateWordEnd e D.rightWord = degreeGateWordEnd f ((D.terminal,D.rightStart)::D.right) := by
  intro f
  have hL : D.leftWord=D.earlier++((D.terminal,D.leftStart)::D.left) := by
    simp [OffShortRawParts.leftWord,List.append_assoc]
  have hR : D.rightWord=D.earlier++((D.terminal,D.rightStart)::D.right) := by
    simp [OffShortRawParts.rightWord,List.append_assoc]
  rw [hL,hR,degree_gate_word_end_append,degree_gate_word_end_append]
  exact ⟨rfl,rfl⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
