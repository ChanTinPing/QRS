module

public import TrueFourCycleRestoreFullPacketChoice
public import TrueFourCycleRestoreActualCellMean
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.GlobalRankLaw
open scoped Topology Classical BigOperators
noncomputable section

set_option maxHeartbeats 1600000 in
/-- The chosen reference at each actual fixed support is a specified
    independent, heterogeneous five-resource score at the actual
    forecasting center, and not a freely chosen bounded function. -/
theorem eventually_restore_actual_cell_choose :
    ∀ᶠ n : ℕ in atTop,∀ v : HigherOffTuple n,∀ F : Finset Edge,
      distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 → adjacentOccupiedInCell v F → 3≤F.card → F.card≤5 →
      let a := v.1
      let b := v.2.1
      let c := v.2.2.1
      let d := v.2.2.2
      let T := physicalCompleteOffers n
      let g := physicalCompleteGraph n
      let H := lowerCommonSteps n
      let G := host g
      let k := nativeTerminalDepth n
      let keep (w : PrefixTrace H) :=
        higherOffNativeKeep n w && decide (restoreRimSeed (G w) a b c d=F ∧
          edge b.val d.val∉G w ∧ ∃ U∈suffixCatalog T (G w),nativeRimInternal a b c d U=true)
      ∃ ref : PrefixTrace H→ℝ,
      (∀ w,keep w=true →
        ∃ R : RestoreActualPacket a b c d F w,∃ U V : Offer,
          faceVerts U={a.val,b.val,c.val} ∧ faceVerts V={a.val,c.val,d.val} ∧
          let os := suffixCatalog T (G w)
          let W := (Measure.pi fun _ : RestoreNamed (nativeRimInternal a b c d) os=>clockMeasure).prod
            (Measure.pi fun i=>nativeEffectivePortLifeLaw (os:=os) (B:=k)
              (restoreRimBan a b c d os) (k-1) (R.edges i))
          ref w=∫ x,restorePackedIndependentScore v T (G w) R.edges U V (nativePrefixMeanDensity n (G w)) x ∂W) ∧
      (mean (restorePrefixLaw n) (fun w=>if keep w then
        |nativeRimRestoreTerm T (G w) (nativePrefixMeanDensity n (G w)) a b c d-ref w| else 0)≤
          8*(n:ℝ)^(-291/100:ℝ)) := by
  filter_upwards [eventually_restore_literal_packet_with_full_coverage,
    eventually_restore_actual_cell_mean_comparison,eventually_higher_off_native_density_and_capacity,
    native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)] with n hP hMean hDensity hNum hn
  intro v F hd hOcc hF3 hF5 a b c d T g H G k keep
  let Λ := restorePrefixLaw n
  let q (w : PrefixTrace H) := nativePrefixMeanDensity n (G w)
  let raw (w : PrefixTrace H) := nativeRimRestoreTerm T (G w) (q w) a b c d
  let os (w : PrefixTrace H) := suffixCatalog T (G w)
  let ext (w : PrefixTrace H) := restoreExternalSuffix a b c d T (G w)
  let μ (w : PrefixTrace H) : Measure (OfferType (ext w)×Fin 1→ℝ) :=
    PriorityClockLaw.clockMeasure clockMeasure
  let D := lowerCommonD n
  let η := 3*(n:ℝ)^(-nativeC4CutA/4)
  obtain ⟨cfg,hCfg⟩ := hP a b c d F
  let bound (w : PrefixTrace H) (R : RestoreActualPacket a b c d F w) :=
    4*(q w)^((Finset.univ\higherOffCellLive v F).card)*
      (((μ w) {y | restorePaidExcess a b c d T (G w) F F.card D η R y}).toReal+
       ((μ w) {y | ¬higherOffTerminalClockGate k y}).toReal)
  let packed (w : PrefixTrace H) (R : RestoreActualPacket a b c d F w) (U V : Offer) :=
    let W := (Measure.pi fun _ : RestoreNamed (nativeRimInternal a b c d) (os w)=>clockMeasure).prod
      (Measure.pi fun i=>nativeEffectivePortLifeLaw (os:=os w) (B:=k)
        (restoreRimBan a b c d (os w)) (k-1) (R.edges i))
    ∫ x,restorePackedIndependentScore v T (G w) R.edges U V (q w) x ∂W
  have hSelect (w : PrefixTrace H) (hw : keep w=true) :
      ∃ z : ℝ, ∃ (R : RestoreActualPacket a b c d F w) (U V : Offer),
        cfg w=some R ∧ faceVerts U={a.val,b.val,c.val} ∧ faceVerts V={a.val,c.val,d.val} ∧
        z=packed w R U V ∧ |raw w-z|≤bound w R := by
    have hKeep := hw
    simp only [Bool.and_eq_true,decide_eq_true_eq,keep] at hKeep
    have hG := hKeep.1
    simp only [higherOffNativeKeep,Bool.and_eq_true,decide_eq_true_eq] at hG
    obtain ⟨R,hR,hFull⟩ := hCfg w hG.1 hKeep.2.1
    have hCan : Canonical (G w) := by
      apply actual_accepted_prefix_host_canonical
      intro e he
      exact (completeInitial_mem n e.1 e.2).mp he |>.1
    have hNodup : (G w).Nodup := host_nodup g (completeInitial_nodup n) w
    have hqBand := hDensity _ hCan hG.2
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    have hqOne : (n:ℝ)^(-49/100:ℝ)≤1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have hb : q w∈Icc (0:ℝ) 1 := ⟨hqBand.1,hqBand.2.1.trans hqOne⟩
    have hk : 0<k := hNum.2.2.1
    obtain ⟨U,V,hU,hV,hA⟩ := restore_actual_one_diag_cell_integral_transfer v T (G w)
      hNodup F R hFull hd hKeep.2.2.1 (k-1) (by omega) hKeep.2.2.2 (q w) hb
    exact ⟨packed w R U V,R,U,V,hR,hU,hV,rfl,hA⟩
  let ref (w : PrefixTrace H) : ℝ := if hw : keep w=true then (hSelect w hw).choose else 0
  have hRef (w : PrefixTrace H) (hw : keep w=true) :
      ∃ (R : RestoreActualPacket a b c d F w) (U V : Offer),
        cfg w=some R ∧ faceVerts U={a.val,b.val,c.val} ∧ faceVerts V={a.val,c.val,d.val} ∧
        ref w=packed w R U V ∧ |raw w-ref w|≤bound w R := by
    unfold ref
    rw [dite_eq_left hw]
    exact (hSelect w hw).choose_spec
  refine ⟨ref,?_,?_⟩
  · intro w hw
    obtain ⟨R,U,V,_,hU,hV,hPacked,_⟩ := hRef w hw
    exact ⟨R,U,V,hU,hV,hPacked⟩
  · exact hMean v F hd hOcc hF3 hF5 cfg keep (fun w=>raw w-ref w) (fun w _ hw=>by
      obtain ⟨R,_,_,hR,_,_,_,hBound⟩ := hRef w hw
      have hBoth := hw
      simp only [keep,Bool.and_eq_true] at hBoth
      exact ⟨hBoth.1,R,hR,hBound⟩)

end
end JSP960.TrueFourCycle
