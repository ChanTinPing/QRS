module

public import TrueFourCycleRestoreHomogeneousTrimRoster
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookPrivateCavity.SameM
open scoped Topology Classical BigOperators
noncomputable section

def RestorePackedCellWitness (n : ℕ) (v : HigherOffTuple n) (M : Finset (Fin 6))
    (ref : PrefixTrace (lowerCommonSteps n)→ℝ) : Prop :=
  (∀ w,restoreActualOneDiagMask n v M w=false → ref w=0) ∧
  (∀ w,higherOffNativeKeep n w=true → restoreActualOneDiagMask n v M w=true →
    let G := host (physicalCompleteGraph n) w
    let T := physicalCompleteOffers n
    let F := M.image (higherOffSixEdges v)
    let os := suffixCatalog T G
    let k := nativeTerminalDepth n
    ∃ R : RestoreActualPacket v.1 v.2.1 v.2.2.1 v.2.2.2 F w,∃ U V : Offer,
      faceVerts U={v.1.val,v.2.1.val,v.2.2.1.val} ∧ faceVerts V={v.1.val,v.2.2.1.val,v.2.2.2.val} ∧
      let W := (Measure.pi fun _ : RestoreNamed (nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2) os=>clockMeasure).prod
        (Measure.pi fun i=>nativeEffectivePortLifeLaw (os:=os) (B:=k)
          (restoreRimBan v.1 v.2.1 v.2.2.1 v.2.2.2 os) (k-1) (R.edges i))
      ref w=∫ x,restorePackedIndependentScore v T G R.edges U V (nativePrefixMeanDensity n G) x ∂W)

theorem restore_same_actual_packed_witness :
    ∃ f : ∀ n,RestoreAxisCellFamily n,
      ∀ᶠ n : ℕ in atTop,∀ v : HigherOffTuple n,∀ M : Finset (Fin 6),
        RestorePackedCellWitness n v M (f n v M) ∧
        mean (restorePrefixLaw n) (fun w=>if higherOffNativeKeep n w then
          |restoreActualOneDiagMaskRaw n v M w-f n v M w| else 0) ≤
            8*(n:ℝ)^(-291/100:ℝ) := by
  let good (n : ℕ) := ∀ v : HigherOffTuple n,∀ M : Finset (Fin 6),∃ f,
    RestorePackedCellWitness n v M f ∧
    mean (restorePrefixLaw n) (fun w=>if higherOffNativeKeep n w then
      |restoreActualOneDiagMaskRaw n v M w-f w| else 0)≤8*(n:ℝ)^(-291/100:ℝ)
  have hG : ∀ᶠ n in atTop,good n := by
    filter_upwards [eventually_restore_actual_single_axis_mask_mean] with n h
    intro v M
    obtain ⟨f,h₀,h₁,h₂⟩ := h v M
    exact ⟨f,⟨h₀,h₁⟩,h₂⟩
  refine ⟨fun n v M=>if h : good n then (h v M).choose else fun _=>0,?_⟩
  filter_upwards [hG] with n hn
  intro v M
  exact (by simpa only [dite_eq_left hn] using (hn v M).choose_spec)

theorem restore_mask_live_rim_card {n : ℕ} (v : HigherOffTuple n) (G : Graph) (F : Finset Edge)
    (hF : restoreRimSeed G v.1 v.2.1 v.2.2.1 v.2.2.2=F) :
    (univ.filter (fun i=>nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2 i∈G) : Finset (Fin 4))=
      higherOffCellLive v F := by
  ext i
  unfold higherOffCellLive
  rw [←hF]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hi
    unfold restoreRimSeed JSP960.BookJointSurvival.within
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi,restore_rim_endpoints_in_labels v i⟩
  · intro hi
    unfold restoreRimSeed JSP960.BookJointSurvival.within at hi
    exact List.mem_toFinset.mp (Finset.mem_of_mem_filter _ hi)

end
end JSP960.TrueFourCycle
