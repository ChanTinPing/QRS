module

public import TerminalEdgeMassNativeSuffixCanonicalNoise
public import CriticalQueryActualLateNativeCriticalNominalEdgeCarrier
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM JSP960.CriticalQuery.FixedSample JSP960.TerminalDegreeAdaptive Filter
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 900000 in
theorem native_terminal_edge_score_eq_original_count (n : ℕ) (r : OriginalRank n) :
    nativeTerminalEdgeMassScore n (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r)=
    nativeActualTerminalEdges n r := by
  let G := actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r
  change ((c4PhaseHost n G).card:ℝ)=((terminalSampleHost n r).edgeFinset.card:ℝ)
  congr 2
  ext e
  induction e using Sym2.ind with
  | mk x y =>
    rw [SimpleGraph.mem_edgeFinset]
    simp only [c4PhaseHost,Finset.mem_filter,Finset.mem_univ,true_and]
    change decide (adjacent G x.val y.val)=true ↔ (terminalSampleHost n r).Adj x y
    rw [decide_eq_true_eq]
    change adjacent G x.val y.val ↔ x.val≠y.val ∧ adjacent G x.val y.val
    refine ⟨fun hx=>⟨?_,hx⟩,And.right⟩
    intro hxy
    change (x.val,y.val)∈G ∨ (y.val,x.val)∈G at hx
    rcases hx with h|h
    · exact (physicalRankTerminal_labels n r h).1.ne hxy
    · exact (physicalRankTerminal_labels n r h).1.ne hxy.symm

theorem canonical_native_actual_terminal_edge_mass_late_noise (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n =>
      prob (nativeRankSampleLaw n) (fun r=>decide (ε*(n:ℝ)≤
        |nativeActualTerminalEdges n r-nativeTerminalEdgeMassMean n (physicalCompleteOffers n)
          (host (physicalCompleteGraph n) (nativeC4OriginalPrefix n r))|))) atTop (𝓝 0) := by
  have H := canonical_native_edge_mass_late_noise_tendsto ε hε
  simp_rw [nativeOriginalEdgeMassLateNoise,native_terminal_edge_score_eq_original_count] at H
  exact H

#print axioms canonical_native_actual_terminal_edge_mass_late_noise

end
end JSP960.TrueFourCycle
