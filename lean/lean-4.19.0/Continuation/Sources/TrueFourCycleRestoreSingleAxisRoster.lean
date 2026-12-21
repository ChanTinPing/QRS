module

public import TrueFourCycleRestoreSingleAxisMaskMean
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity.SameM
open scoped Topology BigOperators Classical
noncomputable section

theorem restore_actual_axis_eq_mask_sum (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :
    cycleFold (restoreOneDiagonalAC n (host (physicalCompleteGraph n) w)) =
      ∑ v : HigherOffTuple n,∑ M : Finset (Fin 6),restoreActualOneDiagMaskRaw n v M w := by
  let T := physicalCompleteOffers n
  let G := host (physicalCompleteGraph n) w
  unfold cycleFold
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>sum_congr rfl fun d _=>?_
  let v : HigherOffTuple n := (a,b,c,d)
  let M := higherOffNativeCell G v
  change (if distinctCycle a b c d then restoreOneDiagonalAC n G a b c d else 0) =
    ∑ A : Finset (Fin 6),restoreActualOneDiagMaskRaw n v A w
  rw [Finset.sum_eq_single M]
  · by_cases hd : distinctCycle a b c d
    · by_cases hb : edge b.val d.val∈G
      · simp [restoreOneDiagonalAC,restoreActualOneDiagMaskRaw,restoreActualOneDiagMask,hd,hb,M,G,v]
      · by_cases hA : ∃ U∈suffixCatalog T G,nativeRimInternal a b c d U=true
        · have hA' := hA
          obtain ⟨U,hU,hI⟩ := hA'
          have hC := (restore_internal_live_forces_chord a b c d G U hI
            (c4_suffix_catalog_eligible T G U hU)).resolve_right hb
          simp [restoreOneDiagonalAC,restoreActualOneDiagMaskRaw,restoreActualOneDiagMask,
            hd,hb,hA,hC,M,G,v,T]
        · have hZ : nativeRimRestoreTerm T G (nativePrefixMeanDensity n G) a b c d=0 := by
            apply restore_raw_empty_internal
            intro U hU
            cases h : nativeRimInternal a b c d U
            · rfl
            · exact False.elim (hA ⟨U,hU,h⟩)
          have hZ' : nativeRimRestoreTerm (physicalCompleteOffers n) (host (physicalCompleteGraph n) w)
              (nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)) a b c d=0 := hZ
          simp [restoreOneDiagonalAC,restoreActualOneDiagMaskRaw,restoreActualOneDiagMask,
            hd,hA,hZ',M,G,v,T]
    · simp [restoreActualOneDiagMaskRaw,restoreActualOneDiagMask,hd,v]
  · intro A _ hAM
    simp [restoreActualOneDiagMaskRaw,restoreActualOneDiagMask,show A≠higherOffNativeCell G v from hAM,G]
  · simp

abbrev RestoreAxisCellFamily (n : ℕ) :=
  HigherOffTuple n→Finset (Fin 6)→PrefixTrace (lowerCommonSteps n)→ℝ

def restorePackedAxisTotal {n : ℕ} (f : RestoreAxisCellFamily n)
    (w : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  ∑ v : HigherOffTuple n,∑ M : Finset (Fin 6),f v M w

/-- Ordered sum of the true first-excess/depth errors. The test for
    each occupied cell already has its original prefix probability;
    nothing is divided by the chance to see that cell. -/
theorem restore_packed_axis_expected_debt (n : ℕ) (hn : 1≤n) (refs : RestoreAxisCellFamily n)
    (hb : ∀ (v : HigherOffTuple n) (M : Finset (Fin 6)),
      mean (restorePrefixLaw n) (fun w=>if higherOffNativeKeep n w then
        |restoreActualOneDiagMaskRaw n v M w-refs v M w| else 0)≤8*(n:ℝ)^(-291/100:ℝ)) :
    mean (restorePrefixLaw n) (fun w=>if higherOffNativeKeep n w then
      |cycleFold (restoreOneDiagonalAC n (host (physicalCompleteGraph n) w))-restorePackedAxisTotal refs w|
      else 0)≤512*(n:ℝ)^(109/100:ℝ) := by
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  refine (higher_off_accepted_abs_roster_aggregate (restorePrefixLaw n) (higherOffNativeKeep n)
    (fun w v M=>restoreActualOneDiagMaskRaw n v M w-refs v M w)
    (fun w=>cycleFold (restoreOneDiagonalAC n (host (physicalCompleteGraph n) w))-restorePackedAxisTotal refs w)
    (fun (_ : HigherOffTuple n) (_ : Finset (Fin 6))=>8*(n:ℝ)^(-291/100:ℝ))
    (fun w _ _=>by
      dsimp only
      rw [restore_actual_axis_eq_mask_sum,restorePackedAxisTotal,←Finset.sum_sub_distrib]
      exact sum_congr rfl (fun _ _=>Finset.sum_sub_distrib.symm)) hb).trans_eq ?_
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_finset,Nat.cast_mul,Nat.cast_pow]
  rw [show (n:ℝ)*(n*(n*n))=(n:ℝ)^4 by ring,←Real.rpow_natCast (n:ℝ) 4]
  calc
    _ = (512:ℝ)*((n:ℝ)^(4:ℝ)*(n:ℝ)^(-291/100:ℝ)) := by norm_num; ring
    _ = _ := by rw [←Real.rpow_add hN]; norm_num

end
end JSP960.TrueFourCycle
