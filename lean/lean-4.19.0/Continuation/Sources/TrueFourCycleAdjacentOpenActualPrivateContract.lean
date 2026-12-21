module

-- Source only. Preserve the same forecast and literal fourth-label mask.
public import TrueFourCycleAdjacentOpenNativePrivateMaskGuard
public import TrueFourCycleAdjacentOpenMaskedGram
public import TrueFourCycleAdjacentOpenGlobalSamePrivateForecast
public import TrueFourCycleAdjacentOpenLocalBoxPaidContract
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.FirstMoment
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

/-- The true fourth mask first excludes all three old labels, then
removes only the physically occupied opposite diagonal. The common
Gram estimate is off-diagonal, not a uniform bound on diagonal peaks. -/
theorem eventually_adjacent_open_actual_private_masked_contraction :
    ∃ C>0,∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g : Graph,
      degreeGateStrongPrefix n r nativeGradientA (lowerCommonSteps n) g →
      let D := lowerCommonD n
      let p := lowerCommonP n
      let os := suffixCatalog (physicalCompleteOffers n) g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      ∀ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),
      Tendsto Γ.depthMap atTop (𝓝 K) →
      |nativePrefixMeanDensity n g-nativeDegreeScale n/(n:ℝ)|≤
        4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ)) →
      (∀ j : Fin 3↪Fin n,(tripleNeighbourFinset g j).card≤20) →
      ∀ (K' : AdjacentWedgeKey n→ℝ),
        (∀ w : AdjacentWedgeKey n,edge w.a.val w.c.val∈g→K' w=0) →
      let m := fun e=>Γ.survive (extendMap K) e 1
      let B := adjacentLocalCentered (n:=n) g m (nativePrefixMeanDensity n g)
      (∀ w : AdjacentWedgeKey n,(∑ d,|B w.c d*B d w.a|)≤28) ∧
      |nativeAdjacentSignedContraction g K' B|≤
        (C*nativePrefixCenterRadius n+10*p+96/D)*(∑ w,|K' w|) := by
  obtain ⟨C,hC,hGram⟩ := eventually_adjacent_native_gram_at_forecast
  refine ⟨C,hC,?_⟩
  filter_upwards [hGram,eventually_adjacent_open_native_mask_at_forecast] with n hGram hMask
  intro r g hg D p os Γ K hK hF hTriple K' hZero m B
  have hDval : D=sharedBFLD n (lowerCommonSteps n) := by
    unfold D
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  have hPval : p=sharedBFLp n (lowerCommonSteps n) := rfl
  rw [show B=signedCenter (adjacentNativePrivateAdjacency n g m) (nativePrefixMeanDensity n g) from
    adjacent_local_centered_eq_private_signed_center g m _]
  let A := signedCenter (adjacentNativePrivateAdjacency n g m) (nativePrefixMeanDensity n g)
  obtain ⟨hDiag,hAbs,hOff,hAnchor⟩ := hGram r g hg K hK hF
  have hH := adjacent_signed_masked_fourth_contraction
    A hDiag AdjacentWedgeKey.v AdjacentWedgeKey.a AdjacentWedgeKey.c
    (fun w=>w.property.1) (fun w=>w.property.2.1) (fun w=>w.property.2.2)
    K' (fun w=>edge w.a.val w.c.val∈g) (fun w d=>edge w.v.val d.val∈g)
    (C*nativePrefixCenterRadius n) (16/D) (10*p+80/D)
    hZero (fun w=>hOff w.c w.a w.property.2.2.symm)
    (fun w=>by rw [hDval]; exact hAnchor w.c w.a w.v)
    (fun w=>by
      rw [hDval,hPval]
      refine le_of_eq_of_le ?_ (hMask r g hg K hK hF hTriple w)
      refine Finset.sum_congr rfl fun d _=>?_
      dsimp only
      split_ifs <;> rfl)
  refine ⟨fun w=>hAbs w.c w.a w.property.2.2.symm,?_⟩
  unfold nativeAdjacentSignedContraction nativeAdjacentOpenMask openWedgeFourthLabels
  rw [show C*nativePrefixCenterRadius n+16/D+(10*p+80/D)=
    C*nativePrefixCenterRadius n+10*p+96/D by ring] at hH
  refine le_of_eq_of_le ?_ hH
  apply congrArg abs
  refine Finset.sum_congr rfl fun w _=>congrArg (K' w * ·) ?_
  refine Finset.sum_congr rfl fun d _=>?_
  dsimp only
  split_ifs <;> rfl

#print axioms eventually_adjacent_open_actual_private_masked_contraction
end
end JSP960.TrueFourCycle
