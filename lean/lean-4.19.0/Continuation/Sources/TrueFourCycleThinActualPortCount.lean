module

public import TrueFourCycleThinPhysicalCarrier
public import TrueFourCycleIndependentOffNativeTrueLongRootForkActualCountSchedule
public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRowCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set Filter Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Matrix
noncomputable section

/-- Sharp actual relative count for each same-host physical port.
This counts the masked rim list itself at fixed endpoints, including
coincident starts. Its finite carrier is the one in the spectral
link estimate and its forbidden labels come from the actual prefix. -/
theorem off_thin_actual_spoke_rim_count_schedule (r : ℕ) :
    ∃ q : ℕ,∀ᶠ N : ℕ in atTop,∀ i G,offLongRootJointGuard r N i G →
      ∀ (u : GraphVertex G) (s t : effectivePhysicalSpoke G u) (m : ℕ)
        (B : Finset ℕ) (hs : ∀ e∈G.toFinset,e.1<e.2),
      2*(q+1)≤ m → m≤longInjectiveMiddleLogCut N 10 →
      let R := longInjectiveMiddleLogCut N 11
      let h := sharedBFLD N i
      let d := (N:ℝ)*sharedBFLp N i
      let ξ := longInjectiveLinkWindowError N i q R
      |((offThinPhysicalRimListRoster G u hs m s t B).card:ℝ)-h^m/d| ≤
        (ξ+4*((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)+(B.card:ℝ))/h)*(h^m/d) := by
  let a := offShortReleaseCutA
  have ha : 0<a := by norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have haε : a/4≤2*sharedCutEta := by
    norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  obtain ⟨q,hSpec⟩ := eventually_longInjective_actual_spectral_width ha haε
  have hv : 0<offLongRootV := by norm_num [offLongRootV,longInjectiveGradGain,
    terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hvg : offLongRootV<longInjectiveGamma := by norm_num [offLongRootV,longInjectiveGradGain,
    longInjectiveGamma,longInjectiveEta,longInjectiveSlack,terminalUniformDegreeExponent,
    terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  refine ⟨q,?_⟩
  filter_upwards [hSpec,off_long_root_actual_clock_numbers,
    eventually_longInjective_actual_window_rate q 11 (by norm_num) offLongRootV hv hvg,
    eventually_ge_atTop (12:ℕ)] with N hSpec hClock hWindow hN
  intro i G hg u s t m B hs hm hJ R h d ξ
  let z : TrackingState := ⟨G,i,fun _=>0,fun _=>0⟩
  have hi : i≤sharedBFLH N := hg.2.1.1.1
  obtain ⟨_,hShape,hStrip⟩ :=
    (sharedBFLBeforeStrips_iff N canonicalBFLM longInjectiveGamma z).mp hg.2.1.1
  have hDegree : ¬longInjectiveDegreeBad N z := hg.2.1.2
  have hOld : t4ActualGood N a i G := hg.1.2.1
  obtain ⟨hρ,hLarge,hWheel⟩ := hSpec i hi G hOld
  obtain ⟨hδ,hD0,hD1,hBase,hSmall,hξ,_⟩ := hWindow i hi
  have hMix := longInjective_actual_nominal_link_window N hN z hi hShape hStrip hDegree q R
    (2*(N:ℝ)^(-longInjectiveWheelDecay a)) hρ hδ.1 (hδ.2.trans (by norm_num))
    hD0 hD1 hBase hξ hSmall hLarge hWheel u
  have hh : 0<h := zero_lt_one.trans_le (hClock i hi).1
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hd : 0<d := mul_pos hN0 (longInjective_density_pos hN hi)
  have hRoom : m≤R := hJ.trans ((Nat.le_succ _).trans (off_long_root_actual_clock_room N hN))
  let F := offThinSpokeBans G u hs B
  have hCount := off_fresh_actual_simple_endpoint_relative (offFreshSpokePhysicalLink G u)
    h d 2 ξ hh hd (by norm_num) m R (q+1) hm hRoom s t F
    (off_fresh_normalized_link_pow_nonneg _ _ hh)
    (by rw [off_fresh_normalized_spoke_link_eq]; exact hMix.1)
    (by rw [off_fresh_normalized_spoke_link_eq]; exact hMix.2.1)
    (by rw [off_fresh_normalized_spoke_link_eq,←one_div]; exact hMix.2.2 m (by omega) hRoom s t)
  rw [off_thin_physical_rim_list_card]
  refine hCount.trans ?_
  have hB : (F.card:ℝ)≤B.card := by exact_mod_cast off_thin_spoke_bans_card_le G u hs B
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add_left
  calc
    _ ≤ ((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)+(B.card:ℝ))*2^2/h := by gcongr
    _ = _ := by ring


/-- Count fresh and old tips at the real terminal edge of an
original positive pair on the sharper thin guard. The old count
uses only the enrolled labels, irrespective of the candidate row. -/
theorem off_thin_actual_tip_width (N i : ℕ) (hN : 12≤N) (G : Graph)
    (hG : G.Sublist (physicalCompleteGraph N))
    (hSharp : sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G)
    (f : CutEdge G) (U : Finset ℕ) :
    let h := sharedBFLD N i
    let δ := longInjectiveDelta N i
    let T := liveProposals (physicalCompleteOffers N) G
    let A := offFreshIncidentOffers T f.val.1 f.val.2
    |(((A.filter (fun τ=>degreeGateThird (canonicalEdge f.val.1 f.val.2) τ∉U)).card:ℝ)-h)|≤δ*h+U.card ∧
    (A.filter (fun τ=>degreeGateThird (canonicalEdge f.val.1 f.val.2) τ∈U)).card≤U.card := by
  intro h δ T A
  have hEnt := physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp f.property))
  have hCanon : canonicalEdge f.val.1 f.val.2=f.val :=
    Prod.ext (min_eq_left hEnt.1.le) (max_eq_right hEnt.1.le)
  have hEq : A=edgeHitChoices T f.val := by
    ext τ
    simp [A,offFreshIncidentOffers,edgeHitChoices,hCanon,mem_faceEdges,and_comm]
  have hRow := (sharedBFL_state_live hN (by norm_num [canonicalBFLM])
    (by norm_num [canonicalBFLM]) hSharp).2.2.2.2 f.val (List.mem_toFinset.mp f.property)
  rw [←incidence_live_eq_tracking,incidence_eq_edgeHitChoices,←hEq] at hRow
  refine ⟨off_short_actual_fresh_row_relative T f.val.1 f.val.2 U h δ hRow,?_⟩
  exact off_native_equal_focus_old_tip_card T f.val.1 f.val.2 U

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
