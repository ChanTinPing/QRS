module

public import CriticalQueryTrueResidualSimplePathsNativeNominal
public import CriticalQueryActualLateNativeHostGate
public import CriticalQueryTrueResidualActualMeanCenteredGram
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset CriticalQuery.Predictable
open TerminalDegreeAdaptive TerminalDegreeAdaptive.ManySpines RemovalProcess TerminalInvariants
open BookJointSurvival BookJointSurvival.Timeline RemovalTerminalLaw
open BookPrivateCavity BookPrivateCavity.SameM
open BookSingleSurvival GlobalRankLaw HistoryExpectation CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

theorem terminal_sampleHost_eq_degree_physical (n : ℕ) (r : OriginalRank n) :
    terminalSampleHost n r=
      degreePhysicalGraph n (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r) := by
  ext x y
  let G := actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r
  have he := degree_site_eq_physical_sample_neighbors G (physical_terminal_sampleHost_canonical n r) x
  change (physicalSampleHost n G).Adj x y ↔ (degreePhysicalGraph n G).Adj x y
  rw [←show y∈neighbors (physicalSampleHost n G) x ↔ (physicalSampleHost n G).Adj x y from by
      simp [neighbors,hostHits],←show y∈degreeSite (degreePhysicalGraph n G) x ↔
      (degreePhysicalGraph n G).Adj x y from by simp [degreeSite,hostHits],he]

def terminalHostP3Bad (n : ℕ) (ε : ℝ) (r : OriginalRank n) : Bool :=
  t4ClassicalBit (∃ x z : Fin n,x≠z ∧
    (residualSimpleThreePaths (terminalSampleHost n r) x z≤(1-ε)*nativeP3Nominal n ∨
    (1+ε)*nativeP3Nominal n≤residualSimpleThreePaths (terminalSampleHost n r) x z))

theorem terminal_host_p3_bad_tendsto {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n=>prob (actualRankLaw (physicalCompleteOffers n)) (terminalHostP3Bad n ε)) atTop (𝓝 0) := by
  have h := native_terminal_uniform_simple_three_paths ε hε
  have hEq (n : ℕ) : prob (actualRankLaw (physicalCompleteOffers n)) (terminalHostP3Bad n ε)=
      greedyMean (physicalCompleteOffers n)
        (fun G=>bit (nativeTerminalP3Bad n ((1-ε)*nativeP3Nominal n) ((1+ε)*nativeP3Nominal n) G))
        (physicalCompleteGraph n).length (physicalCompleteGraph n) := by
    rw [←actual_rank_terminal_query_eq_uniform_deletion (physicalCompleteOffers n) (physicalCompleteGraph n)
      (completeInitial_nodup n) _ _ le_rfl]
    congr 1
    funext r
    unfold terminalHostP3Bad nativeTerminalP3Bad
    simp_rw [terminal_sampleHost_eq_degree_physical]
  simp_rw [hEq]
  exact h

theorem terminal_host_p3_extract (n : ℕ) (ε : ℝ) (r : OriginalRank n)
    (h : terminalHostP3Bad n ε r=false) (x z : Fin n) (hxz : x≠z) :
    (1-ε)*nativeP3Nominal n<residualSimpleThreePaths (terminalSampleHost n r) x z ∧
    residualSimpleThreePaths (terminalSampleHost n r) x z<(1+ε)*nativeP3Nominal n := by
  constructor
  · apply lt_of_not_ge
    intro hh
    have ht : terminalHostP3Bad n ε r=true := (t4ClassicalBit_iff _).mpr ⟨x,z,hxz,Or.inl hh⟩
    simp [h] at ht
  · apply lt_of_not_ge
    intro hh
    have ht : terminalHostP3Bad n ε r=true := (t4ClassicalBit_iff _).mpr ⟨x,z,hxz,Or.inr hh⟩
    simp [h] at ht

#print axioms terminal_host_p3_bad_tendsto
end
end JSP960.CriticalQuery.FixedSample

