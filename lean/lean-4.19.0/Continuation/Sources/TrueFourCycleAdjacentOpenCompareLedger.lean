module

-- Source-only: keep the true transfer, passive comparison, and signed effective aggregation separate.
public import TrueFourCycleAdjacentOpenLiteralContraction
public import TrueFourCycleAdjacentNativeRoster
public import TrueFourCycleAdjacentOpenMaskedGram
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

def nativeAdjacentOpenMask {n : ℕ} (G : Graph) (w : AdjacentWedgeKey n) (d : Fin n) : Prop :=
  edge w.a.val w.c.val∉G ∧ edge w.v.val d.val∉G

def nativeAdjacentSignedContraction {n : ℕ} (G : Graph) (K : AdjacentWedgeKey n→ℝ)
    (B : Fin n→Fin n→ℝ) : ℝ :=
  ∑ w,K w*(∑ d∈openWedgeFourthLabels w.v w.a w.c,
    if nativeAdjacentOpenMask G w d then B w.c d*B d w.a else 0)

theorem native_open_covariance_swap_absolute {n : ℕ}
    (G : Graph) (J K : AdjacentWedgeKey n→ℝ) (B : Fin n→Fin n→ℝ) (C : ℝ)
    (hB : ∀ w : AdjacentWedgeKey n,(∑ d,|B w.c d*B d w.a|)≤C) :
    |nativeAdjacentSignedContraction G J B-nativeAdjacentSignedContraction G K B|≤
      C*(∑ w,|J w-K w|) := by
  let F (w : AdjacentWedgeKey n) : ℝ := ∑ d∈openWedgeFourthLabels w.v w.a w.c,
    if nativeAdjacentOpenMask G w d then B w.c d*B d w.a else 0
  have hF (w : AdjacentWedgeKey n) : |F w|≤C := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    refine (Finset.sum_le_sum (g:=fun d=>|B w.c d*B d w.a|) (fun d _=>?_)).trans ?_
    · split
      · exact le_rfl
      · rw [abs_zero]
        exact abs_nonneg _
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun d _ _=>abs_nonneg _)).trans (hB w)
  change |(∑ w,J w*F w)-(∑ w,K w*F w)|≤_
  rw [←Finset.sum_sub_distrib]
  simp_rw [←sub_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [abs_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hF w) (abs_nonneg _)

theorem native_open_passive_swap_absolute {n : ℕ}
    (G : Graph) (K : AdjacentWedgeKey n→ℝ) (L B : Fin n→Fin n→ℝ) :
    |nativeAdjacentSignedContraction G K L-nativeAdjacentSignedContraction G K B|≤
      ∑ w,∑ d∈openWedgeFourthLabels w.v w.a w.c,if nativeAdjacentOpenMask G w d then
        |K w*(L w.c d*L d w.a-B w.c d*B d w.a)| else 0 := by
  unfold nativeAdjacentSignedContraction
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply Finset.sum_le_sum
  intro w _
  rw [←mul_sub,←Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine Finset.sum_le_sum (fun d _=>?_ )
  by_cases h : nativeAdjacentOpenMask G w d <;> simp [h]

/-- The comparison is done before replacing the genuine marginals. In
particular the true row payment C is not the private signed Gram payment.
The effective K is first literal (trimmed); K' is a proved common-field
replacement with the same absent-diagonal mask. -/
theorem native_adjacent_open_four_charge
    (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    (K' : AdjacentWedgeKey n→ℝ) (B : Fin n→Fin n→ℝ)
    (C C' P ρ τ η : ℝ) :
    let G := host (physicalCompleteGraph n) h
    let L := nativeAdjacentTruePassive (n:=n) G
    let J (w : AdjacentWedgeKey n) := nativeAdjacentTrueByKey w h
    let K (w : AdjacentWedgeKey n) := nativeAdjacentEffectiveByKey w h
    (∀ w : AdjacentWedgeKey n,(∑ d,|L w.c d*L d w.a|)≤C) →
    (∑ w,∑ d∈openWedgeFourthLabels w.v w.a w.c,if nativeAdjacentOpenMask G w d then
      |K w*(L w.c d*L d w.a-B w.c d*B d w.a)| else 0)≤P →
    (∀ w : AdjacentWedgeKey n,(∑ d,|B w.c d*B d w.a|)≤C') →
    (∀ x,B x x=0) →
    (∀ w : AdjacentWedgeKey n,edge w.a.val w.c.val∈G → K' w=0) →
    (∀ w : AdjacentWedgeKey n,|(∑ d,B w.c d*B d w.a)|≤ρ) →
    (∀ w : AdjacentWedgeKey n,|B w.c w.v*B w.v w.a|≤τ) →
    (∀ w : AdjacentWedgeKey n,(∑ d : Fin n,if edge w.v.val d.val∈G then |B w.c d*B d w.a| else 0)≤η) →
    |cycleFold (nativeAdjacentOpenAllRim n G)|≤
      4*(C*(∑ w,|J w-K w|)+P+C'*(∑ w,|K w-K' w|)+(ρ+τ+η)*(∑ w,|K' w|)) := by
  intro G L J K hTrue hPass hPriv hDiag hZero hGram hAnchor hOcc
  have hLit : cycleFold (nativeAdjacentOpenAllRim n G)=4*nativeAdjacentSignedContraction G J L := by
    have hC4 := native_adjacent_open_exact_actual_wedge_contraction n h hGood
    dsimp only at hC4
    rw [hC4]
    unfold nativeAdjacentSignedContraction
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hm : nativeAdjacentOpenMask G w d
    · rw [ite_eq_left hm]
      unfold nativeAdjacentOpenMask G at hm
      rw [ite_eq_left hm]
    · rw [ite_eq_right hm, mul_zero]
      unfold nativeAdjacentOpenMask G at hm
      rw [ite_eq_right hm]
  have hT := native_open_covariance_swap_absolute G J K L C hTrue
  have hP := (native_open_passive_swap_absolute G K L B).trans hPass
  have hR := native_open_covariance_swap_absolute G K K' B C' hPriv
  have hS : |nativeAdjacentSignedContraction G K' B|≤(ρ+τ+η)*(∑ w,|K' w|) := by
    unfold nativeAdjacentSignedContraction openWedgeFourthLabels nativeAdjacentOpenMask
    refine le_of_eq_of_le ?_ (adjacent_signed_masked_fourth_contraction B hDiag
      (fun w : AdjacentWedgeKey n=>w.v) (fun w=>w.a) (fun w=>w.c)
      (fun w=>w.property.1) (fun w=>w.property.2.1) (fun w=>w.property.2.2)
      K' (fun w=>edge w.a.val w.c.val∈G) (fun w d=>edge w.v.val d.val∈G)
      ρ τ η hZero hGram hAnchor ?_)
    · refine congrArg abs (Finset.sum_congr rfl fun w _=>congrArg (fun x : ℝ=>K' w*x) (Finset.sum_congr rfl fun d _=>?_))
      by_cases hm : edge w.a.val w.c.val∉G ∧ edge w.v.val d.val∉G
      · rw [ite_eq_left hm,ite_eq_left hm]
      · rw [ite_eq_right hm,ite_eq_right hm]
    intro w
    refine le_of_eq_of_le ?_ (hOcc w)
    refine Finset.sum_congr rfl fun d _=>?_
    by_cases h : edge w.v.val d.val∈G
    · rw [ite_eq_left h,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right h]
  have hh : |nativeAdjacentSignedContraction G J L|≤
      C*(∑ w,|J w-K w|)+P+C'*(∑ w,|K w-K' w|)+(ρ+τ+η)*(∑ w,|K' w|) := by
    have h12 := abs_sub_le (nativeAdjacentSignedContraction G J L)
      (nativeAdjacentSignedContraction G K L) 0
    have h23 := abs_sub_le (nativeAdjacentSignedContraction G K L)
      (nativeAdjacentSignedContraction G K B) 0
    have h34 := abs_sub_le (nativeAdjacentSignedContraction G K B)
      (nativeAdjacentSignedContraction G K' B) 0
    simp only [sub_zero] at h12 h23 h34
    linarith only [h12,h23,h34,hT,hP,hR,hS]
  rw [hLit,abs_mul,abs_of_nonneg (show (0:ℝ)≤4 by norm_num)]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

#print axioms native_adjacent_open_four_charge
end
end JSP960.TrueFourCycle
