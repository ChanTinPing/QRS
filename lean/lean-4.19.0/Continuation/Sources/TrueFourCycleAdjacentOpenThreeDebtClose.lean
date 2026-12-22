module

-- Source-only: retain the already averaged true-to-trimmed debt literally.
public import TrueFourCycleAdjacentTrueTransferPaid
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open scoped BigOperators Classical
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

/-- The true row debt here is the exact random variable with the proved
guarded mean in the preceding source. In particular we never multiply
a tiny trimmed-to-common error by the coarse true passive row. -/
theorem native_adjacent_open_after_true_debt
    (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    (K' : AdjacentWedgeKey n→ℝ) (B : Fin n→Fin n→ℝ)
    (C P ρ τ η : ℝ) :
    let G := host (physicalCompleteGraph n) h
    let L := nativeAdjacentTruePassive (n:=n) G
    let K (w : AdjacentWedgeKey n) := nativeAdjacentEffectiveByKey w h
    (∑ w,∑ d∈openWedgeFourthLabels w.v w.a w.c,if nativeAdjacentOpenMask G w d then
      |K w*(L w.c d*L d w.a-B w.c d*B d w.a)| else 0)≤P →
    (∀ w : AdjacentWedgeKey n,(∑ d,|B w.c d*B d w.a|)≤C) →
    (∀ x,B x x=0) →
    (∀ w : AdjacentWedgeKey n,edge w.a.val w.c.val∈G → K' w=0) →
    (∀ w : AdjacentWedgeKey n,|(∑ d,B w.c d*B d w.a)|≤ρ) →
    (∀ w : AdjacentWedgeKey n,|B w.c w.v*B w.v w.a|≤τ) →
    (∀ w : AdjacentWedgeKey n,(∑ d,if edge w.v.val d.val∈G then |B w.c d*B d w.a| else 0)≤η) →
    |cycleFold (nativeAdjacentOpenAllRim n G)|≤
      4*(nativeAdjacentGenuineTransferDebt n h+P+C*(∑ w,|K w-K' w|)
        +(ρ+τ+η)*(∑ w,|K' w|)) := by
  intro G L K hPass hPriv hDiag hZero hGram hAnchor hOcc
  let J (w : AdjacentWedgeKey n) := nativeAdjacentTrueByKey w h
  have hLit : cycleFold (nativeAdjacentOpenAllRim n G)=4*nativeAdjacentSignedContraction G J L := by
    have hC4 := native_adjacent_open_exact_actual_wedge_contraction n h hGood
    dsimp only at hC4
    rw [hC4]
    unfold nativeAdjacentSignedContraction
    apply congrArg (fun y : ℝ=>4*y)
    refine Finset.sum_congr rfl fun w _=>?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _=>?_
    rw [mul_ite,mul_zero]
    exact if_congr Iff.rfl rfl rfl
  have hT : |nativeAdjacentSignedContraction G J L-nativeAdjacentSignedContraction G K L|≤
      nativeAdjacentGenuineTransferDebt n h := le_rfl
  have hP := (native_open_passive_swap_absolute G K L B).trans hPass
  have hR := native_open_covariance_swap_absolute G K K' B C hPriv
  have hS : |nativeAdjacentSignedContraction G K' B|≤(ρ+τ+η)*(∑ w,|K' w|) := by
    unfold nativeAdjacentSignedContraction openWedgeFourthLabels nativeAdjacentOpenMask
    refine le_of_eq_of_le ?_ (adjacent_signed_masked_fourth_contraction B hDiag
      (fun w : AdjacentWedgeKey n=>w.v) (fun w=>w.a) (fun w=>w.c)
      (fun w=>w.property.1) (fun w=>w.property.2.1) (fun w=>w.property.2.2)
      K' (fun w=>edge w.a.val w.c.val∈G) (fun w d=>edge w.v.val d.val∈G)
      ρ τ η hZero hGram hAnchor ?_)
    · apply congrArg abs
      refine Finset.sum_congr rfl fun w _=>?_
      apply congrArg (fun y : ℝ=>K' w*y)
      refine Finset.sum_congr rfl fun d _=>?_
      split_ifs <;> rfl
    · intro w
      refine le_of_eq_of_le ?_ (hOcc w)
      refine Finset.sum_congr rfl fun d _=>?_
      by_cases hM : edge w.v.val d.val∈G
      · rw [ite_eq_left hM,ite_eq_left hM]
      · rw [ite_eq_right hM,ite_eq_right hM]
  rw [hLit,abs_mul,abs_of_nonneg (show (0:ℝ)≤4 by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h12 := abs_sub_le (nativeAdjacentSignedContraction G J L)
    (nativeAdjacentSignedContraction G K L) 0
  have h23 := abs_sub_le (nativeAdjacentSignedContraction G K L)
    (nativeAdjacentSignedContraction G K B) 0
  have h34 := abs_sub_le (nativeAdjacentSignedContraction G K B)
    (nativeAdjacentSignedContraction G K' B) 0
  simp only [sub_zero] at h12 h23 h34
  linarith only [h12,h23,h34,hT,hP,hR,hS]

#print axioms native_adjacent_open_after_true_debt
end
end JSP960.TrueFourCycle
