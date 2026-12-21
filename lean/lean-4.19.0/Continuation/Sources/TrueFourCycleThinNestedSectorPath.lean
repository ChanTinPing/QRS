module

public import TrueFourCycleThinActualSectorAtlas
public import TrueFourCycleThinNestedNativeCoverage
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

theorem off_thin_actual_nested_host_exact (N d L : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) :
    offThinRetainedSectorHost N d L G base .nested=
      offThinNestedSignedScore N d (longInjectiveMiddleLogCut N 10) G base := by
  unfold offThinRetainedSectorHost offThinNestedSignedScore
  let B := offThinNestedBank N d (longInjectiveMiddleLogCut N 10) G
  let A := offThinOriginalBank N d G
  let P := offThinRetainedSectorSelect N d L G base .nested
  rw [off_thin_original_cell_bank_score N d G base P,
    off_thin_original_cell_bank_score N d G base (fun z=>z∈B)]
  suffices A.filter P=A.filter (fun z=>z∈B) by rw [this]
  ext z
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro hz
  unfold P B
  obtain ⟨he,_,hZ⟩ := (off_thin_original_bank_mem N d G z).mp hz
  have he' : z.1∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp he)),List.mem_toFinset.mp he⟩
  unfold offThinRetainedSectorSelect
  rw [off_thin_original_mark_tag_nested_iff N d L G base z.1 z.2.2 he' z hZ,
    off_thin_native_nested_retained_iff N d _ G z (off_thin_original_bank_native N d G hG z hz),and_comm]

theorem off_thin_actual_nested_path (r L : ℕ) (base : Offer) :
    ∃ D : ℕ→ℕ→ℕ,∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i)→
      OffThinRetainedSectorPathSmall r L base depth .nested := by
  apply off_thin_choose_bill_depth r
    (fun N d G=>offThinRetainedSectorHost N d L G base .nested) (offThinNestedBill L)
    _ (off_thin_native_nested_abs_bill_vanishes r L base)
  filter_upwards [off_thin_native_nested_abs_annealed r L base] with N hPay
  intro i hi
  obtain ⟨D,hD⟩ := hPay i (mem_Ico.mp hi).2
  refine ⟨D,?_⟩
  intro d hd
  refine (degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers N) (offLongRootJointGuard r N)
    _ _ i 0 (physicalCompleteGraph N) ?_).trans (hD d hd)
  intro G hg
  rw [off_thin_actual_nested_host_exact N d L G base hg.1.2.2]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
