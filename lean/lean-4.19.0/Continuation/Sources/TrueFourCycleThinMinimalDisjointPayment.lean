module

public import TrueFourCycleThinRepeatedPayment
public import TrueFourCycleIndependentOffNativeMinimalDisjointJointPayment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

def offThinMinimalDisjointSelect (extra equal : Bool) (N d : ℕ)
    (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject) : Prop :=
  z∈offNativeMinimalDisjointSideRoster extra equal N d z.2.1.1.length z.2.1.2.length
    (longInjectiveCommonCount z) G base

theorem off_thin_original_minimal_disjoint_annealed
    (extra equal : Bool) (r L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∃ D : ℕ,∀ d≥D,
      ordinaryJointThinChargeMean r N i (fun G=>
        |offThinNativeSignedSector N d G base (fun z=>decide (
          offThinMinimalDisjointSelect extra equal N d G base z ∧
          1≤degreeGateNativePositiveCount N d G z ∧
          degreeGateNativePositiveCount N d G z≤longInjectiveMiddleLogCut N 10)) true|)
        ≤offNativeMinimalDisjointJointPrice extra L N i := by
  filter_upwards [off_native_minimal_disjoint_selected_joint_annealed extra equal r L base] with N hPay
  intro i hi
  obtain ⟨D,hD⟩ := hPay i (mem_Ico.mp hi).2 (mem_Ico.mp hi).1
  refine ⟨D,?_⟩
  intro d hd
  let J := longInjectiveMiddleLogCut N 10
  let P (G : Graph) := offThinMinimalDisjointSelect extra equal N d G base
  let R (G : Graph) (u k a : ℕ) := offThinOriginalCell N d u k a G (P G)
  have hSubset (G : Graph) (u k a : ℕ) :
      R G u k a⊆offNativeMinimalDisjointSideRoster extra equal N d (k+a) (k+(u-k-a)) k G base := by
    intro z hz
    obtain ⟨hN,_⟩ := mem_inter.mp (mem_filter.mp hz).1
    have hSel : offThinMinimalDisjointSelect extra equal N d G base z := (mem_filter.mp hz).2
    obtain ⟨_,_,hl,hr,hk⟩ := longInjective_native_sector_unpack _ _ _ _ _ _ _ hN
    unfold offThinMinimalDisjointSelect at hSel
    have hK : longInjectiveCommonCount z=k := longInjective_common_count_unique _ _ hk
    simpa only [hl,hr,hK] using hSel
  unfold ordinaryJointThinChargeMean
  refine (degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers N) (offLongRootJointGuard r N)
    _ _ i 0 (physicalCompleteGraph N) ?_).trans (hD d hd R hSubset)
  intro G hg
  have hG : G.Sublist (physicalCompleteGraph N) := hg.1.2.2
  rw [off_thin_original_cell_bank_score N d G base (fun z=>P G z ∧
    1≤degreeGateNativePositiveCount N d G z ∧ degreeGateNativePositiveCount N d G z≤J)]
  simp_rw [off_thin_original_cell_grid_dial N d J 1 G hG (P G)]
  unfold offNativeMinimalDisjointDialOn
  rw [show Icc 1 J=(range (J+1)).erase 0 from by
    ext u
    simp only [mem_Icc,mem_range,mem_erase]
    omega]

#print axioms off_thin_original_minimal_disjoint_annealed
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
