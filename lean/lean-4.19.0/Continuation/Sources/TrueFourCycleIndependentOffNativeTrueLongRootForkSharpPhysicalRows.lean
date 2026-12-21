module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkPhysicalRow
public import TrueFourCycleIndependentOffNativeTrueLongRootForkSharpReturn
public import TrueFourCycleLongInjectiveSingleFace
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

theorem off_long_root_actual_sharp_physical_rows
    (N i : ℕ) (hN : 12≤N) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (hSharp : sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G)
    (x : GraphVertex G) (v : effectivePhysicalSpoke G x) :
    let h := sharedBFLD N i
    let δ := longInjectiveDelta N i
    |(∑ w,effectivePhysicalLink G x h v w)-1|≤δ := by
  intro h δ
  let T := liveProposals (physicalCompleteOffers N) G
  have hh : 0<h := by
    unfold h sharedBFLD
    exact mul_pos (by exact_mod_cast (show 0<N by omega))
      (pow_pos (longInjective_density_pos hN hSharp.1) _)
  have hData := sharedBFL_state_live hN (by norm_num [canonicalBFLM])
    (by norm_num [canonicalBFLM]) hSharp
  have hWidth := hData.2.2.2.2 v.1.val (List.mem_toFinset.mp v.1.2)
  rw [←incidence_live_eq_tracking,incidence_eq_edgeHitChoices] at hWidth
  rw [off_long_root_actual_physical_row N G hG x v h]
  change |((edgeHitChoices T v.1.val).card:ℝ)/h-1|≤δ
  change |((edgeHitChoices T v.1.val).card:ℝ)-h|≤δ*h at hWidth
  rw [←div_self hh.ne',←sub_div,abs_div,abs_of_pos hh]
  exact (div_le_div_of_nonneg_right hWidth hh.le).trans_eq (mul_div_cancel_right₀ _ hh.ne')

theorem off_long_root_actual_physical_link_symm (G : Graph) (x : GraphVertex G) (h : ℝ) :
    (effectivePhysicalLink G x h).transpose=effectivePhysicalLink G x h := by
  ext u v
  change (if offEndpoint x.val v.1.val≠offEndpoint x.val u.1.val ∧
    edge (offEndpoint x.val v.1.val) (offEndpoint x.val u.1.val)∈G.toFinset then h⁻¹ else 0)=_
  simp only [effectivePhysicalLink,ne_comm,edge_comm]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
