module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshMovingLiveRow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- The first two fresh debts, now on the original selected root
itself. The leading coefficient is exactly h times the original
signed shared-clock mass per positive ordered pair. -/
theorem off_short_fresh_actual_root_name_error (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let ζ := offShortReleaseStripe N i
    let η := offShortReleaseRelativeEta N i
    ∃ D : ℕ,∀ d≥D+offShortReleaseCutoff L N+1,
    ∀ G,offShortReleaseGood N i G→∀ dial∈Icc (0:ℝ) 1,
    ∀ (B a b k : ℕ) (base : Offer) (shared : Bool) (e : CutEdge G),
      k+1+a+b≤offShortReleaseCutoff L N →
      let A := offShortFreshActualRootSelected N d k a b L B G base shared e
      let K := offShortFreshActualFixedRootKeys N d k a b L B G base shared e
      let M := degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1
      |(∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 dial z)-
        (K.card:ℝ)*h*((-1:ℝ)^(k+1+a+b)*M)|≤
      (K.card:ℝ)*(2*h*η+ζ*h+(offShortReleaseOldCap L N:ℝ))*M := by
  have hv : 0<offShortReleaseV := off_short_release_exponents.1
  have hv5 : 5*offShortReleaseV<offDeepGamma := by
    norm_num [offShortReleaseV,offDeepEta,offDeepGamma,offDeepM]
  filter_upwards [off_short_actual_fresh_complete_row_price L,off_short_release_actual_eta L,
    off_fresh_short_deep_gradient_parameters hv hv5,eventually_ge_atTop (12:ℕ)] with N hFull hEta hNum hN
  intro i hi h ζ η
  have hi' : i≤actualCut offDeepEta N := by
    norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hi ⊢
    exact hi
  have hEq : sharedBFLD N i=h := by
    change sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨_,_,hh,hInv,hζ₁,_,_⟩ := hNum i hi'
  rw [hEq] at hh hInv
  have hh' : 0<h := by linarith
  have hη : 0≤η := (hEta i hi).2.2.1
  obtain ⟨D,hD⟩ := hFull i hi
  refine ⟨D,?_⟩
  intro d hd G hg dial hb B a b k base shared e hk A K M
  let T := liveProposals (physicalCompleteOffers N) G
  have hGroup := off_short_actual_fresh_root_complete_rows_exact N d k a b L B G base shared e dial (by omega)
  have hM : 0≤M := by
    exact mul_nonneg (by unfold degreeGateModelQ; positivity) (degree_gate_fork_mass_pos h hh' a b (k+1))
  let X (w : DegreeGateWord×DegreeGateWord) :=
    let f := degreeGateWordEnd e.val w.1
    ∑ z∈offShortActualCompleteFreshTipRow T e.val w.1 w.2 f.1 f.2,
      degreeGateNativeMarkedCoefficient N d G 1 dial z
  let s := h*((-1:ℝ)^(k+1+a+b)*M)
  have hS : (K.card:ℝ)*h*((-1:ℝ)^(k+1+a+b)*M)= ∑ _w∈K,s := by simp [s]; ring
  rw [hS,hGroup,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _w∈K,(2*h*η+ζ*h+(offShortReleaseOldCap L N:ℝ))*M := by
      apply Finset.sum_le_sum
      intro w hw
      obtain ⟨z,hz,hzw⟩ := Finset.mem_image.mp hw
      obtain ⟨hZ,he⟩ := Finset.mem_filter.mp hz
      have hWL := congrArg Prod.fst hzw
      have hWR := congrArg Prod.snd hzw
      let f := degreeGateWordEnd e.val w.1
      have hfe : f=degreeGateWordEnd z.1 z.2.1.1 := by unfold f; rw [he,hWL]
      have hCan : canonicalEdge f.1 f.2=f := by
        rw [hfe]
        exact (off_short_actual_fresh_selected_positive_exact N d k a b L B G base shared z hZ).2.2.1
      let U := offNativePairFootprint e.val w.1 w.2
      let P := offShortActualCompleteFreshTipRow T e.val w.1 w.2 f.1 f.2
      have hRep : z∈P := by
        have h := off_short_actual_fresh_selected_mem_complete_row N d k a b L B G base shared z hZ
        simpa only [P,hfe,he,hWL,hWR] using h
      have hfG : f∈G.toFinset := by
        obtain ⟨τ,hτ,_⟩ := Finset.mem_map.mp hRep
        obtain ⟨hI,_⟩ := Finset.mem_filter.mp hτ
        obtain ⟨hL,hI⟩ := Finset.mem_filter.mp hI
        apply List.mem_toFinset.mpr
        exact eligible_iff_edges.mp ((Finset.mem_filter.mp hL).2) f (hCan ▸ hI)
      have hRow := off_short_actual_fresh_live_row N i hN G hg ⟨f,hfG⟩
      have hSub : P⊆offShortActualFreshSelected N d k a b L B G base shared := by
        unfold P f
        · obtain ⟨hW,hV,hCan',hEnd,hA,hB,hNe,hCut,hDef,hl,ha,hb,hCutoff,hBit,hRoot⟩ :=
            off_short_actual_fresh_selected_positive_exact N d k a b L B G base shared z hZ
          rw [←he,←hWL,←hWR]
          exact off_short_actual_complete_fresh_row_subset N d k a b L B G base shared z.1
            z.2.1.1 z.2.1.2 _ _ hRoot hA hB hNe hCut hW hV hCan'.symm
            (hEnd.trans hCan'.symm) hDef hl ha hb hCutoff (by omega) hBit
      have hPaid := hD d hd a b k hk G hg dial hb base shared B e.val w.1 w.2 f.1 f.2 ζ hRow hSub
      have hCap : (U.card:ℝ)≤offShortReleaseOldCap L N := by
        have hFull := (off_short_actual_fresh_selected_positive_exact N d k a b L B G base shared z hZ).2.2.2.2.2.2.2.2.1
        rw [he,hWL,hWR] at hFull
        exact_mod_cast (show U.card≤offShortReleaseOldCap L N by unfold offShortReleaseOldCap U; omega)
      have hPcap : (P.card:ℝ)≤2*h := by
        unfold P offShortActualCompleteFreshTipRow
        rw [Finset.card_map]
        have hCnt : (((offFreshIncidentOffers T f.1 f.2).filter
            (fun τ=>degreeGateThird (canonicalEdge f.1 f.2) τ∉U)).card:ℝ)≤
            (offFreshIncidentOffers T f.1 f.2).card := by
          exact_mod_cast Finset.card_filter_le _ _
        have hUpper := (abs_le.mp hRow).2
        have hz := mul_le_mul_of_nonneg_right hζ₁ hh'.le
        change ((offFreshIncidentOffers T f.1 f.2).card:ℝ)-h≤ζ*h at hUpper
        change ζ*h≤1*h at hz
        refine hCnt.trans ?_
        linarith only [hUpper,hz]
      exact hPaid.trans (mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_le_mul_of_nonneg_right hPcap hη,hCap]) hM)
    _ = _ := by simp; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
