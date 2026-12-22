module

public import TrueFourCycleRestoreActualCellChoose
public import TrueFourCycleRestoreAxisAssembly
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open scoped Topology BigOperators Classical
noncomputable section

def restoreActualOneDiagMask (n : ℕ) (v : HigherOffTuple n) (M : Finset (Fin 6))
    (w : PrefixTrace (lowerCommonSteps n)) : Bool :=
  let G := host (physicalCompleteGraph n) w
  decide (distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
    M=higherOffNativeCell G v ∧ edge v.2.1.val v.2.2.2.val∉G ∧
      ∃ U∈suffixCatalog (physicalCompleteOffers n) G,nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2 U=true)

def restoreActualOneDiagMaskRaw (n : ℕ) (v : HigherOffTuple n) (M : Finset (Fin 6))
    (w : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let G := host (physicalCompleteGraph n) w
  if restoreActualOneDiagMask n v M w then
    nativeRimRestoreTerm (physicalCompleteOffers n) G (nativePrefixMeanDensity n G)
      v.1 v.2.1 v.2.2.1 v.2.2.2
  else 0

theorem restore_actual_mask_valid (n : ℕ) (v : HigherOffTuple n) (M : Finset (Fin 6))
    (w : PrefixTrace (lowerCommonSteps n)) (h : restoreActualOneDiagMask n v M w=true) :
    let F := M.image (higherOffSixEdges v)
    distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
      adjacentOccupiedInCell v F ∧ 3≤F.card ∧ F.card≤5 := by
  intro F
  let G := host (physicalCompleteGraph n) w
  have h' : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
      M=higherOffNativeCell G v ∧ edge v.2.1.val v.2.2.2.val∉G ∧
      ∃ U∈suffixCatalog (physicalCompleteOffers n) G,nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2 U=true :=
    of_decide_eq_true h
  have hCan : Canonical G := by
    apply actual_accepted_prefix_host_canonical
    intro e he
    exact (completeInitial_mem n e.1 e.2).mp he |>.1
  have hF : restoreRimSeed G v.1 v.2.1 v.2.2.1 v.2.2.2=F := by
    unfold F
    rw [h'.2.1,restore_seed_eq_literal_mask v G hCan]
  obtain ⟨U,hU,hI⟩ := h'.2.2.2
  have hE := c4_suffix_catalog_eligible _ _ U hU
  have hC := (restore_internal_live_forces_chord _ _ _ _ G U hI hE).resolve_right h'.2.2.1
  have hS : higherOffSixEdges v (1:Fin 6)∈F := by
    unfold F
    rw [h'.2.1]
    exact mem_image.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,
      List.mem_toFinset.mpr hC⟩,rfl⟩
  have hBound := restore_one_diagonal_full_support_bounds v G hCan 4 h'.2.2.1 U hE hI
  change 3≤(restoreRimSeed G _ _ _ _).card ∧ (restoreRimSeed G _ _ _ _).card≤5 at hBound
  rw [hF] at hBound
  exact ⟨h'.1,Or.inl hS,hBound⟩

set_option maxHeartbeats 1100000 in
theorem eventually_restore_actual_single_axis_mask_mean :
    ∀ᶠ n : ℕ in atTop,∀ v : HigherOffTuple n,∀ M : Finset (Fin 6),
      ∃ ref : PrefixTrace (lowerCommonSteps n)→ℝ,
        (∀ w,restoreActualOneDiagMask n v M w=false → ref w=0) ∧
        (∀ w,higherOffNativeKeep n w=true → restoreActualOneDiagMask n v M w=true →
          let G := host (physicalCompleteGraph n) w
          let T := physicalCompleteOffers n
          let F := M.image (higherOffSixEdges v)
          let os := suffixCatalog T G
          let k := nativeTerminalDepth n
          ∃ R : RestoreActualPacket v.1 v.2.1 v.2.2.1 v.2.2.2 F w,∃ U V : Offer,
            faceVerts U={v.1.val,v.2.1.val,v.2.2.1.val} ∧
            faceVerts V={v.1.val,v.2.2.1.val,v.2.2.2.val} ∧
            let W := (Measure.pi fun _ : RestoreNamed (nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2) os=>clockMeasure).prod
              (Measure.pi fun i=>nativeEffectivePortLifeLaw (os:=os) (B:=k)
                (restoreRimBan v.1 v.2.1 v.2.2.1 v.2.2.2 os) (k-1) (R.edges i))
            ref w=∫ x,restorePackedIndependentScore v T G R.edges U V (nativePrefixMeanDensity n G) x ∂W) ∧
        mean (restorePrefixLaw n) (fun w=>if higherOffNativeKeep n w then
          |restoreActualOneDiagMaskRaw n v M w-ref w| else 0) ≤
          8*(n:ℝ)^(-291/100:ℝ) := by
  filter_upwards [eventually_restore_actual_cell_choose] with n hPick
  intro v M
  let F := M.image (higherOffSixEdges v)
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let G : PrefixTrace H → Graph := host g
  let mask := restoreActualOneDiagMask n v M
  let keep (w : PrefixTrace H) :=
    higherOffNativeKeep n w && decide (restoreRimSeed (G w) v.1 v.2.1 v.2.2.1 v.2.2.2=F ∧
      edge v.2.1.val v.2.2.2.val∉G w ∧ ∃ U∈suffixCatalog T (G w),
        nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2 U=true)
  by_cases hValid : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
      adjacentOccupiedInCell v F ∧ 3≤F.card ∧ F.card≤5
  · obtain ⟨f,hPacked,hBound⟩ := hPick v F hValid.1 hValid.2.1 hValid.2.2.1 hValid.2.2.2
    let ref (w : PrefixTrace H) := if mask w then f w else 0
    have hKeep (w : PrefixTrace H) (h : higherOffNativeKeep n w=true) (hm : mask w=true) :
        keep w=true := by
      have hm' : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
          M=higherOffNativeCell (G w) v ∧ edge v.2.1.val v.2.2.2.val∉G w ∧
          ∃ U∈suffixCatalog T (G w),nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2 U=true :=
        of_decide_eq_true hm
      have hCan : Canonical (G w) := by
        apply actual_accepted_prefix_host_canonical
        intro e he
        exact (completeInitial_mem n e.1 e.2).mp he |>.1
      have hF : restoreRimSeed (G w) v.1 v.2.1 v.2.2.1 v.2.2.2=F := by
        unfold F
        rw [hm'.2.1,restore_seed_eq_literal_mask v (G w) hCan]
      simp only [keep,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨h,hF,hm'.2.2⟩
    refine ⟨ref,(fun w h=>by simp [ref,mask,h]),?_,?_⟩
    · intro w hk hm
      obtain ⟨R,U,V,hU,hV,hRv⟩ := hPacked w (hKeep w hk hm)
      exact ⟨R,U,V,hU,hV,by simpa [ref,mask,hm] using hRv⟩
    · refine (le_trans ?_ hBound)
      unfold mean
      refine sum_le_sum fun w hw=>mul_le_mul_of_nonneg_left ?_
        ((restorePrefixLaw n).weight_nonneg w hw)
      let raw := nativeRimRestoreTerm T (G w) (nativePrefixMeanDensity n (G w))
        v.1 v.2.1 v.2.2.1 v.2.2.2
      change (if higherOffNativeKeep n w=true then |restoreActualOneDiagMaskRaw n v M w-ref w| else 0) ≤
        if keep w=true then |raw-f w| else 0
      have hRaw : restoreActualOneDiagMaskRaw n v M w = (if mask w=true then raw else 0) := rfl
      rw [hRaw]
      by_cases hh : higherOffNativeKeep n w=true
      · rw [ite_eq_left hh]
        by_cases hm : mask w=true
        · rw [ite_eq_left hm,ite_eq_left (hKeep w hh hm)]
          simp only [ref,ite_eq_left hm,le_refl]
        · simp only [ref,ite_eq_right hm,sub_self,abs_zero]
          split <;> positivity
      · rw [ite_eq_right hh]
        split <;> positivity
  · have hf (w : PrefixTrace H) : mask w=false := by
      cases h : mask w
      · rfl
      · exact False.elim (hValid (restore_actual_mask_valid n v M w h))
    refine ⟨fun _=>0,fun _ _=>rfl,fun w _ h=>?_ ,?_⟩
    · have hh := hf w
      change mask w=true at h
      rw [h] at hh
      contradiction
    · have hZ : mean (restorePrefixLaw n) (fun w=>if higherOffNativeKeep n w then
            |restoreActualOneDiagMaskRaw n v M w-0| else 0)=0 := by
        unfold mean
        apply sum_eq_zero
        intro w _
        have hMask : restoreActualOneDiagMask n v M w=false := hf w
        simp [restoreActualOneDiagMaskRaw,hMask]
      rw [hZ]
      positivity

end
end JSP960.TrueFourCycle
