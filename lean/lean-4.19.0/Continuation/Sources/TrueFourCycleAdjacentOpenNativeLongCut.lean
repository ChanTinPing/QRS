module

-- Source only. Sum genuine long native open cells over actual rows, once each.
public import TrueFourCycleAdjacentOpenLiteralCoarseRowTransport
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PreparedCalibration
open scoped Classical Topology BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _
local instance (n L v a b : ℕ) : Fintype (ValidAnchoredInitialLink n L v a b) := Fintype.ofFinite _

abbrev AdjacentNativeMissingWords {n : ℕ} (G : Graph) (L : ℕ) :=
  Σ w : {w : AdjacentWedgeKey n // edge w.a.val w.c.val∉G.toFinset},
    {x : ValidAnchoredInitialLink n L w.val.v.val w.val.a.val w.val.c.val //
      adjacentLiteralOpenCellLive G w.val.v.val x.val.val}

def adjacentNativeMissingRowsEquiv {n : ℕ} (G : Graph) (L : ℕ) :
    AdjacentNativeMissingWords (n:=n) G L ≃
      Σ z : Fin n×Fin n,AdjacentNativeOpenRowWords G L z.1 z.2 true where
  toFun j := ⟨(j.1.val.v,j.1.val.c),⟨⟨j.1.val,rfl,rfl,j.1.property⟩,j.2⟩⟩
  invFun j := ⟨⟨j.2.1.val,j.2.1.property.2.2⟩,j.2.2⟩
  left_inv j := by cases j; rfl
  right_inv j := by
    rcases j with ⟨⟨v,e⟩,⟨⟨w,hv,he,hAbsent⟩,x⟩⟩
    change w.v=v at hv
    change w.c=e at he
    subst v
    subst e
    rfl

private theorem adjacent_open_all_missing_mass_eq_rows {n : ℕ}
    (hist : PrefixTrace (lowerCommonSteps n)) (L : ℕ) :
    let G := host (physicalCompleteGraph n) hist
    (∑ j : AdjacentNativeMissingWords (n:=n) G L,
      |nativeOpenWedgeCanonicalEffectiveCell n j.1.val.triangle j.1.val.v.val j.2.val.val.val
        j.1.val.roots (fun _=>1) hist|) =
    ∑ v : Fin n,∑ e : Fin n,adjacentOpenLiteralRowMass hist v e true L := by
  intro G
  let E := adjacentNativeMissingRowsEquiv (n:=n) G L
  let f (j : AdjacentNativeMissingWords (n:=n) G L) :=
    |nativeOpenWedgeCanonicalEffectiveCell n j.1.val.triangle j.1.val.v.val j.2.val.val.val
      j.1.val.roots (fun _=>1) hist|
  calc
    _ = ∑ j : (Σ z : Fin n×Fin n,AdjacentNativeOpenRowWords G L z.1 z.2 true),f (E.symm j) :=
      (Equiv.sum_comp E.symm f).symm
    _ = ∑ z : Fin n×Fin n,adjacentOpenLiteralRowMass hist z.1 z.2 true L := Fintype.sum_sigma _
    _ = _ := Fintype.sum_prod_type _

def nativeAdjacentEffectiveBelowLogSquare {n : ℕ} (w : AdjacentWedgeKey n)
    (hist : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  ∑ L∈(adjacentOpenNativeActiveLengths n).filter (fun L=>L<⌈(Real.log (n:ℝ))^2⌉₊),
    ∑ x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val,
      nativeOpenWedgeCanonicalEffectiveCell n w.triangle w.v.val x.val.val w.roots (fun _=>1) hist

set_option maxHeartbeats 600000 in
theorem eventually_adjacent_open_native_omit_long_absolute (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ hist : PrefixTrace (lowerCommonSteps n),
      let G := host (physicalCompleteGraph n) hist
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) hist →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) G →
      0<lowerCommonD n →
      (∑ w : AdjacentWedgeKey n,|nativeAdjacentEffectiveByKey w hist-
        nativeAdjacentEffectiveBelowLogSquare w hist|)≤(n:ℝ)^(-B) := by
  filter_upwards [eventually_adjacent_open_literal_factorial_rows B] with n hN
  intro hist G hGood hHost hD
  let S := adjacentOpenNativeActiveLengths n
  let M := ⌈(Real.log (n:ℝ))^2⌉₊
  let F := S.filter fun L=>¬L<M
  let C (w : AdjacentWedgeKey n) (L : ℕ)
    (x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val) :=
      nativeOpenWedgeCanonicalEffectiveCell n w.triangle w.v.val x.val.val w.roots (fun _=>1) hist
  have hF (L : ℕ) (hL : L∈F) : 2≤L ∧ 4*L≤nativeTerminalDepth n :=
    (mem_filter.mp (mem_filter.mp hL).1).2
  have hM (L : ℕ) (hL : L∈F) : M≤L := le_of_not_gt (mem_filter.mp hL).2
  have hSplit (w : AdjacentWedgeKey n) :
      nativeAdjacentEffectiveByKey w hist-nativeAdjacentEffectiveBelowLogSquare w hist =
      ∑ L∈F,∑ x,C w L x := by
    rw [adjacent_open_effective_by_key_active_lengths]
    unfold nativeAdjacentEffectiveBelowLogSquare
    change (∑ L∈S,∑ x,C w L x)-(∑ L∈S.filter (fun L=>L<M),∑ x,C w L x)=_
    rw [←sum_filter_add_sum_filter_not S (fun L=>L<M) (fun L=>∑ x,C w L x)]
    ring
  have hZero (w : AdjacentWedgeKey n) (L : ℕ) (x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val)
      (hO : edge w.a.val w.c.val∈G.toFinset) : C w L x=0 := by
    have hC : conePathClosure x.val.val=edge w.a.val w.c.val := by
      unfold conePathClosure
      rw [x.val.property.1,x.val.property.2.1]
    unfold C nativeOpenWedgeCanonicalEffectiveCell
    dsimp only
    rw [ite_eq_right fun h=>h.2.1 (hC.symm ▸ hO)]
  have hL1 (w : AdjacentWedgeKey n) (L : ℕ) (hL : L∈F) :
      |(∑ x,C w L x)|≤
        if edge w.a.val w.c.val∉G.toFinset then
          ∑ x : {x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val //
            adjacentLiteralOpenCellLive G w.v.val x.val.val},|C w L x.val| else 0 := by
    by_cases hO : edge w.a.val w.c.val∈G.toFinset
    · rw [ite_eq_right (not_not_intro hO),sum_eq_zero (fun x _=>hZero w L x hO),abs_zero]
    · rw [ite_eq_left hO]
      have hEq := adjacent_open_canonical_sum_live_subtype w hist (hF L hL).1
      dsimp only at hEq
      change |(∑ x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val,nativeOpenWedgeCanonicalEffectiveCell n w.triangle w.v.val x.val.val
        w.roots (fun _=>1) hist)|≤_
      rw [hEq]
      exact abs_sum_le_sum_abs _ _
  have hFold (L : ℕ) :
      (∑ w : AdjacentWedgeKey n, if edge w.a.val w.c.val∉G.toFinset then
        ∑ x : {x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val //
          adjacentLiteralOpenCellLive G w.v.val x.val.val},|C w L x.val| else 0) =
      ∑ v : Fin n,∑ e : Fin n,adjacentOpenLiteralRowMass hist v e true L := by
    let P (w : AdjacentWedgeKey n) := edge w.a.val w.c.val∉G.toFinset
    let V (w : AdjacentWedgeKey n) := ∑ x : {x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val //
          adjacentLiteralOpenCellLive G w.v.val x.val.val},|C w L x.val|
    let W (w : AdjacentWedgeKey n) := if P w then V w else 0
    have H := Fintype.sum_subtype_add_sum_subtype P W
    have hPos (w : {w // P w}) : W w.val=V w.val := ite_eq_left w.property
    have hNeg (w : {w // ¬P w}) : W w.val=0 := ite_eq_right w.property
    simp_rw [hPos,hNeg,sum_const_zero,add_zero] at H
    change (∑ w,W w)=_
    rw [←H]
    refine (Fintype.sum_sigma (fun j : AdjacentNativeMissingWords (n:=n) G L=>|C j.1.val L j.2.val|)).symm.trans ?_
    exact adjacent_open_all_missing_mass_eq_rows hist L
  simp_rw [hSplit]
  calc
    _ ≤ ∑ w : AdjacentWedgeKey n,∑ L∈F,if edge w.a.val w.c.val∉G.toFinset then
        ∑ x : {x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val //
          adjacentLiteralOpenCellLive G w.v.val x.val.val},|C w L x.val| else 0 :=
      sum_le_sum (fun w _=>(abs_sum_le_sum_abs _ _).trans (sum_le_sum (hL1 w)))
    _ = ∑ v : Fin n,∑ e : Fin n,∑ L∈F,adjacentOpenLiteralRowMass hist v e true L := by
      rw [sum_comm]
      simp_rw [hFold]
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [sum_comm]
    _ ≤ _ := (hN hist hGood hHost hD F hF).2 hM true

#print axioms eventually_adjacent_open_native_omit_long_absolute
end
end JSP960.TrueFourCycle
