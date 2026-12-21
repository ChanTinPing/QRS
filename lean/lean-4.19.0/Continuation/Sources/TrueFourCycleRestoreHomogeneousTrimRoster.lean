module

public import TrueFourCycleRestoreNativeCellCalibration
public import TrueFourCycleRestoreCalibrationPaddedRatio
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.PrefixMixture
open scoped Topology Classical BigOperators
noncomputable section

def restoreHomogeneousTrimCell (n : ℕ) (v : HigherOffTuple n) (M : Finset (Fin 6))
    (w : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  if restoreActualOneDiagMask n v M w then
    restoreHomogeneousAxisTerm n (host (physicalCompleteGraph n) w) v.1 v.2.1 v.2.2.1 v.2.2.2
  else 0

theorem restore_actual_prefix_four_vertices_bounded (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :
    ∀ e∈(host (physicalCompleteGraph n) w).toFinset,e.2<n := by
  intro e he
  have h := host_subset (physicalCompleteGraph n) w e (List.mem_toFinset.mp he)
  exact (completeInitial_mem n e.1 e.2).mp h |>.2

theorem restore_no_active_homogeneous_cell {n : ℕ} (a b c d : Fin n) (G : Graph)
    (hd : distinctCycle a b c d) (hG : ∀ e∈G.toFinset,e.2<n)
    (hD : 0<lowerCommonD n) (hAbs : edge b.val d.val∉G)
    (hNone : ¬∃ U∈suffixCatalog (physicalCompleteOffers n) G,nativeRimInternal a b c d U=true) :
    restoreHomogeneousAxisTerm n G a b c d=0 := by
  obtain ⟨T,U,hT,hU,_,_,_⟩ := restore_single_diagonal_shapes a b c d G hd hAbs
  have hIT : nativeRimInternal a b c d T=true := by
    apply decide_eq_true
    rw [hT]
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [restoreRimVertices]
  have hIU : nativeRimInternal a b c d U=true := by
    apply decide_eq_true
    rw [hU]
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [restoreRimVertices]
  rw [restore_homo_axis_literal_mark_average_chart a b c d G hG hd hD T U hT hU]
  simp [show T∉suffixCatalog (physicalCompleteOffers n) G from fun h=>hNone ⟨T,h,hIT⟩,
    show U∉suffixCatalog (physicalCompleteOffers n) G from fun h=>hNone ⟨U,h,hIU⟩]

theorem restore_homogeneous_trim_roster_exact (n : ℕ) (hD : 0<lowerCommonD n)
    (w : PrefixTrace (lowerCommonSteps n)) :
    cycleFold (restoreHomogeneousAxisTrim n (host (physicalCompleteGraph n) w)) =
    ∑ v : HigherOffTuple n,∑ M : Finset (Fin 6),restoreHomogeneousTrimCell n v M w := by
  let G := host (physicalCompleteGraph n) w
  unfold cycleFold
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>sum_congr rfl fun d _=>?_
  let v : HigherOffTuple n := (a,b,c,d)
  let M := higherOffNativeCell G v
  change (if distinctCycle a b c d then restoreHomogeneousAxisTrim n G a b c d else 0) =
    ∑ A : Finset (Fin 6),restoreHomogeneousTrimCell n v A w
  rw [Finset.sum_eq_single M]
  · by_cases hd : distinctCycle a b c d
    · by_cases hb : edge b.val d.val∈G
      · simp [restoreHomogeneousTrimCell,restoreActualOneDiagMask,restoreHomogeneousAxisTrim,M,G,v,hd,hb]
      · by_cases hA : ∃ U∈suffixCatalog (physicalCompleteOffers n) G,nativeRimInternal a b c d U=true
        · simp [restoreHomogeneousTrimCell,restoreActualOneDiagMask,restoreHomogeneousAxisTrim,M,G,v,hd,hb,hA]
        · have h₀ := restore_no_active_homogeneous_cell a b c d G hd
            (restore_actual_prefix_four_vertices_bounded n w) hD hb hA
          rw [restoreHomogeneousAxisTrim,if_pos hd,if_pos hb,h₀]
          simp [restoreHomogeneousTrimCell,restoreActualOneDiagMask,M,G,v,hd,hb,hA]
    · simp [restoreHomogeneousTrimCell,restoreActualOneDiagMask,M,G,v,hd]
  · intro A _ hAM
    simp [restoreHomogeneousTrimCell,restoreActualOneDiagMask,show A≠higherOffNativeCell G v from hAM,G]
  · simp

theorem restore_full_diamond_cell_pays_five {n : ℕ} (v : HigherOffTuple n) (G : Graph)
    (hd : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2)
    (T U : Offer) (hT : faceVerts T={v.1.val,v.2.1.val,v.2.2.1.val})
    (hU : faceVerts U={v.1.val,v.2.2.1.val,v.2.2.2.val})
    (hG : ∀ e∈G.toFinset,e.2<n)
    (hAct : T∈suffixCatalog (physicalCompleteOffers n) G ∧ U∈suffixCatalog (physicalCompleteOffers n) G) :
    5≤(restoreRimSeed G v.1 v.2.1 v.2.2.1 v.2.2.2).card := by
  have hInj := restore_five_resource_injective v hd
  obtain ⟨hab,hac,had,hbc,_,hcd⟩ := hd
  have hF := (restore_left_face_flag _ _ _ G hG hab hac hbc T hT).mp hAct.1
  have hS := (restore_right_face_flag _ _ _ G hG hac had hcd U hU).mp hAct.2
  have hLive : ∀ i : RestorePorts,restoreFiveResource v i∈G := by
    intro i
    cases i with
    | inl i =>
        fin_cases i
        · exact hF.1
        · exact hF.2.1
        · exact hS.1
        · exact hS.2.1
    | inr i => cases i; exact hF.2.2
  have hSubset : (Finset.univ : Finset RestorePorts).image (restoreFiveResource v)⊆
      restoreRimSeed G v.1 v.2.1 v.2.2.1 v.2.2.2 := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    unfold restoreRimSeed JSP960.BookJointSurvival.within
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hLive i),
      restore_five_resource_covers v i _ (Finset.mem_singleton_self _)⟩
  have h := Finset.card_le_card hSubset
  have hCard : Fintype.card RestorePorts=5 := by decide
  simpa only [Finset.card_image_of_injective _ hInj,Finset.card_univ,hCard] using h

end
end JSP960.TrueFourCycle
