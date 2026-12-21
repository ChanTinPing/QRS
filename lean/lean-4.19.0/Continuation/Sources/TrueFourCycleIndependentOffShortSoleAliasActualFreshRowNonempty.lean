module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshReverseKey
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Every restored same-host physical row has a fresh name when
the full footprint is at the actual cutoff. This is why the
unmarked positive roster does not lose a port at a good host. -/
theorem off_short_actual_fresh_full_row_nonempty (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ G,offShortReleaseGood N i G→
      let T := liveProposals (physicalCompleteOffers N) G
      ∀ f : CutEdge G,∀ U : Finset ℕ,U.card≤offShortReleaseOldCap L N →
      ((offFreshIncidentOffers T f.val.1 f.val.2).filter
        (fun τ=>degreeGateThird f.val τ∉U)).Nonempty := by
  let v := offShortReleaseV
  have hv : 0<v := off_short_release_exponents.1
  have hGap : v<2*offDeepEta := by norm_num [v,offShortReleaseV,offDeepEta]
  have hNcast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSmall := ((tendsto_rpow_neg_atTop (sub_pos.mpr hGap)).comp hNcast).eventually_le_const
    (show (0:ℝ)<1/8 by norm_num)
  have hGrow := ((tendsto_rpow_atTop hv).comp hNcast).eventually_ge_atTop ((2*L+3:ℕ):ℝ)
  have hζ := ((tendsto_rpow_neg_atTop (show 0<offDeepA by norm_num [offDeepA])).comp hNcast).eventually_le_const (show (0:ℝ)<1/4 by norm_num)
  filter_upwards [hSmall,hGrow,hζ,off_short_release_cutoff_scalar L,
    off_short_release_actual_harmonic_grid,eventually_ge_atTop (12:ℕ)]
    with N hSmall hGrow hζ hCut hGrid hN
  dsimp only [Function.comp_apply] at hSmall hGrow hζ
  intro i hi G hg T f U hCap
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  have hi' : i≤actualCut offDeepEta N := by
    norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hi ⊢
    exact hi
  have h₀ := (wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
      (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi').2.2.1
  have hN₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hh : 0<h := (Real.rpow_pos_of_pos hN₀ _).trans_le h₀
  change (N:ℝ)^(2*offDeepEta)≤h at h₀
  have hK : (U.card:ℝ)≤h/4 := by
    have hSize : (offShortReleaseOldCap L N:ℝ)≤2*(N:ℝ)^v := by
      unfold offShortReleaseOldCap
      push_cast at hCut hGrow ⊢
      unfold v at hGrow ⊢
      linarith only [hCut.1,hGrow]
    have hPow : (N:ℝ)^v≤h/8 := by
      have hMul := mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hN₀.le (2*offDeepEta))
      rw [←Real.rpow_add hN₀,show -(2*offDeepEta-v)+2*offDeepEta=v by ring] at hMul
      nlinarith only [hMul,h₀]
    exact (by exact_mod_cast hCap : (U.card:ℝ)≤offShortReleaseOldCap L N).trans (by linarith)
  have hS : f.val.1≤f.val.2 :=
    (physicalCompleteGraph_labels N (hg.2.2.subset (List.mem_toFinset.mp f.property))).1.le
  have hEq : canonicalEdge f.val.1 f.val.2=f.val :=
    Prod.ext (min_eq_left hS) (max_eq_right hS)
  have hEqR : offFreshIncidentOffers T f.val.1 f.val.2=trackingWedges (physicalCompleteOffers N) G f.val := by
    ext τ
    simp [offFreshIncidentOffers,trackingWedges,T,liveProposals,hEq,mem_offerEdges,mem_faceEdges,and_assoc]
  have hRows := (off_short_alias_actual_wheel_corridor N hN hGrid.1 i G hg).2.2.2.2
    f.val (List.mem_toFinset.mp f.property)
  let m₀ := lowerCommonM₀ N
  let m := m₀-3*(i:ℝ)
  have hm₀ : 0 < m₀ := by unfold m₀; linarith [hGrid.1,Nat.cast_nonneg (α:=ℝ) (lowerCommonSteps N)]
  have hScale : ((N:ℝ)/m₀^2)*m^2=h := by unfold h m m₀ wheelCutDensity wheelCutMass; field_simp
  change ((1-(N:ℝ)^(-offDeepA))*(((N:ℝ)/m₀^2)*m^2)≤_) ∧ _ at hRows
  rw [hScale,←hEqR] at hRows
  have hRow : |((offFreshIncidentOffers T f.val.1 f.val.2).card:ℝ)-h|≤(N:ℝ)^(-offDeepA)*h := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hRows.1,hRows.2]
  have hz := off_short_actual_fresh_row_relative T f.val.1 f.val.2 U h ((N:ℝ)^(-offDeepA)) hRow
  dsimp only at hz
  rw [hEq] at hz
  have hGood := (abs_le.mp hz).1
  have hη := mul_le_mul_of_nonneg_right hζ hh.le
  apply Finset.card_pos.mp
  exact_mod_cast (show 0<(((offFreshIncidentOffers T f.val.1 f.val.2).filter
    (fun τ=>degreeGateThird f.val τ∉U)).card:ℝ) by linarith only [hh,hGood,hη,hK])

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
