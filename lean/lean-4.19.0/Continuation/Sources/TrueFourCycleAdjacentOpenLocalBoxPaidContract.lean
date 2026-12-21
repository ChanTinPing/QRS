module

-- Source only. Preserve the exact already-priced true→trimmed contraction debt.
public import TrueFourCycleAdjacentOpenLocalBoxContract
public import TrueFourCycleAdjacentTrueTransferPaid
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

/-- Exact actual score, plus only the row/total geometric budgets for
the true, trimmed and grouped kernels. The x→private input is a
fixed-pair absolute Gram box, not an L1 assumption. -/
theorem adjacent_open_actual_paid_contract_with_local_box
    (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    (K' : AdjacentWedgeKey n→ℝ) :
    let G := rawProxyHost n h
    let H := adjacentLocalLiveNbr (n:=n) G
    let c := nativePrefixMeanDensity n G
    let r := fun (e : RawProxyEdge n h)=>nativeRawProxyFull n h e.val 1
    let _L := adjacentLocalCentered (n:=n) G r c
    let _J := fun (w : AdjacentWedgeKey n)=>nativeAdjacentTrueByKey w h
    let K := fun (w : AdjacentWedgeKey n)=>nativeAdjacentEffectiveByKey w h
    ∀ (x m : RawProxyEdge n h→ℝ) (degree R E C₂ eps I : ℝ),
    let X := adjacentLocalCentered (n:=n) G x c
    let B := adjacentLocalCentered (n:=n) G m c
    c∈Set.Icc 0 1 →
    (∀ e,x e∈Set.Icc 0 1) →
    (∑ e,|r e-x e|)≤E →
    0≤degree → 0≤R →
    (∀ d,((H d).card:ℝ)≤degree) →
    (∀ rev : Bool,∀ w : AdjacentWedgeKey n,w.c∉H w.v→K (if rev then adjacentOpenSwap n w else w)=0) →
    (∀ rev : Bool,∀ v c₀ : Fin n,c₀∈H v→
      (∑ a : Fin n,adjacentOpenDenseWedge (fun w=>
        |K (if rev then adjacentOpenSwap n w else w)|) v a c₀)≤R) →
    (∀ w : AdjacentWedgeKey n,(∑ d,|X w.c d*X d w.a|)≤C₂) →
    (∀ w : AdjacentWedgeKey n,(∑ d,|X w.c d*X d w.a-B w.c d*B d w.a|)≤eps) →
    |nativeAdjacentSignedContraction G K' B|≤I →
    |cycleFold (nativeAdjacentOpenAllRim n G)|≤
      4*(nativeAdjacentGenuineTransferDebt n h+8*degree*R*E+C₂*(∑ w,|K w-K' w|)+eps*(∑ w,|K' w|)+I) := by
  intro G H c r L J K x m degree R E C₂ eps I X B hc hx hL1 hd hR hH hZero hRows hX hBox hEnd
  have hPr (e : RawProxyEdge n h) : r e∈Set.Icc (0:ℝ) 1 :=
    raw_proxy_full_marginal_mem_unit (rawProxyFaces n h) G e.val 1
  have hP₁ := adjacent_open_raw_passive_coarse_l1 G H (fun v c=>adjacent_local_live_nbr_symm G c v) K L X
    degree R hH hR (adjacent_local_centered_unit_box (n:=n) G r hc hPr)
    (adjacent_local_centered_unit_box (n:=n) G x hc hx) hZero hRows
  have hDense : (∑ i : Fin n,∑ j : Fin n, |L i j-X i j|)≤2*E :=
    (adjacent_local_centered_dense_l1_le (n:=n) G r x c).trans (mul_le_mul_of_nonneg_left hL1 (by norm_num))
  have hPass : |nativeAdjacentSignedContraction G K L-nativeAdjacentSignedContraction G K X|
      ≤8*degree*R*E := by
    refine (native_open_passive_swap_absolute G K L X).trans
      (hP₁.trans ((mul_le_mul_of_nonneg_left hDense (by positivity)).trans_eq ?_))
    ring
  have hRaw : |nativeAdjacentSignedContraction G J L-nativeAdjacentSignedContraction G K L|=
      nativeAdjacentGenuineTransferDebt n h := by
    unfold nativeAdjacentGenuineTransferDebt
    dsimp only
    exact congrArg abs (congrArg₂ (·-·)
      (adjacent_open_raw_passive_normalize_on_mask G J).symm
      (adjacent_open_raw_passive_normalize_on_mask G K).symm)
  have hTrim := native_open_covariance_swap_absolute G K K' X C₂ hX
  have hLocal := adjacent_open_masked_local_box_swap G K' X B eps hBox
  let F := nativeAdjacentSignedContraction (n:=n) G
  have h₁ := abs_sub_le (F J L) (F K L) 0
  have h₂ := abs_sub_le (F K L) (F K X) 0
  have h₃ := abs_sub_le (F K X) (F K' X) 0
  have h₄ := abs_sub_le (F K' X) (F K' B) 0
  simp only [F,sub_zero] at h₁ h₂ h₃ h₄
  have hB : |nativeAdjacentSignedContraction G J L|≤
      nativeAdjacentGenuineTransferDebt n h+8*degree*R*E+C₂*(∑ w,|K w-K' w|)+eps*(∑ w,|K' w|)+I := by
    linarith only [h₁,h₂,h₃,h₄,hRaw,hPass,hTrim,hLocal,hEnd]
  have hLit : cycleFold (nativeAdjacentOpenAllRim n G)=4*nativeAdjacentSignedContraction G J L := by
    have hC4 := native_adjacent_open_exact_actual_wedge_contraction n h hGood
    dsimp only at hC4
    refine hC4.trans ?_
    rw [←show nativeAdjacentSignedContraction G J (nativeAdjacentTruePassive G)=
        nativeAdjacentSignedContraction G J L from adjacent_open_raw_passive_normalize_on_mask G J]
    unfold nativeAdjacentSignedContraction
    apply congrArg (fun y : ℝ=>4*y)
    refine Finset.sum_congr rfl fun w _=>?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _=>?_
    rw [mul_ite,mul_zero]
    exact if_congr Iff.rfl rfl rfl
  rw [hLit,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  exact mul_le_mul_of_nonneg_left hB (by norm_num)

#print axioms adjacent_open_actual_paid_contract_with_local_box
end
end JSP960.TrueFourCycle
