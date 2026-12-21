module

public import TrueFourCycleNativeConeCanonicalCell
@[expose] public section

/-! One fixed oriented anchor triple. Exterior and depth errors
are summed in absolute value under the same literal prefix law.
This lemma makes no statement about cancellation between cone scores. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance (N L v a b : ℕ) : Fintype (ValidAnchoredInitialLink N L v a b) := Fintype.ofFinite _

set_option maxHeartbeats 28000000 in
theorem eventually_native_canonical_anchored_cone_transfer (W : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (v a c : ℕ) (roots : Fin 3→{e // e∈faceEdges T})
      (t : Fin 3→ℝ),
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      let q := nativeTerminalDepth n
      Function.Injective roots → (∀ j,t j≤1) →
      (∑ L∈Finset.range (2*q+1),if 3≤L then
        ∑ y : ValidAnchoredInitialLink n L v a c,
          ∑ h∈Q.outcomes,Q.weight h*
            |nativeConeCanonicalOwnCell n T v y.val.val roots t h-
              nativeConeCanonicalEffectiveCell n T v y.val.val roots t h|
        else 0)≤(n:ℝ)^(-9/4:ℝ)+6*(n:ℝ)^(-W) := by
  classical
  filter_upwards [eventually_canonical_native_long_full_exterior W,
    eventually_native_anchored_cone_error_annealed W,eventually_actual_native_canonical_cone_cell]
    with n hOuter hDepth hCell
  intro T v a c roots t Q q hRoot ht
  let V (L : ℕ) := ValidAnchoredInitialLink n L v a c
  let loss (L : ℕ) (y : V L) (h : PrefixTrace (lowerCommonSteps n)) :=
    nativeConeCanonicalExterior n T v y.val.val roots t h
  let cost (L : ℕ) (y : V L) (h : PrefixTrace (lowerCommonSteps n)) :=
    nativeConeCanonicalTail n v y.val.val h
  let err (L : ℕ) (y : V L) (h : PrefixTrace (lowerCommonSteps n)) :=
    nativeConeCanonicalOwnCell n T v y.val.val roots t h-
      nativeConeCanonicalEffectiveCell n T v y.val.val roots t h
  let agg (E : (L : ℕ)→V L→PrefixTrace (lowerCommonSteps n)→ℝ) (L : ℕ) :=
    if 3≤L then ∑ y : V L,∑ h∈Q.outcomes,Q.weight h*E L y h else 0
  let S := Finset.range (2*q+1)
  have hPoint (L : ℕ) (hL : L∈S) : agg (fun L y h=>|err L y h|) L≤
      (1/2:ℝ)*agg loss L+agg cost L := by
    have hLq : L≤2*q := by have := Finset.mem_range.mp hL; omega
    unfold agg
    split
    next hThree =>
      simp only [if_pos hThree]
      calc
        _≤∑ y : V L,∑ h∈Q.outcomes,Q.weight h*((1/2:ℝ)*loss L y h+cost L y h) :=
          Finset.sum_le_sum (fun y _=>Finset.sum_le_sum (fun h hh=>
            mul_le_mul_of_nonneg_left
              (hCell T L v y.val.val roots t h hRoot ht hLq) (Q.weight_nonneg h hh)))
        _=_ := by simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]
    next hNot => simp only [if_neg hNot,mul_zero,zero_add,le_refl]
  have hTail : (∑ L∈S,agg cost L)≤5*(n:ℝ)^(-W) := by
    have hh := hDepth v a c cost (fun L _ _ y h=>by
      have hp := native_cone_canonical_tail_nonneg n v y.val.val h
      rw [abs_of_nonneg (show 0≤cost L y h from hp)]
      rfl)
    have hpt (L : ℕ) : (if 3≤L then ∑ y : V L,
        ∑ h∈Q.outcomes,Q.weight h*|cost L y h| else 0)=agg cost L := by
      unfold agg
      split
      · exact Finset.sum_congr rfl (fun y _=>Finset.sum_congr rfl (fun x _=>by
          rw [abs_of_nonneg (show 0≤cost L y x from native_cone_canonical_tail_nonneg n v y.val.val x)]))
      · rfl
    exact (Finset.sum_congr rfl (fun L _=>(hpt L).symm)).le.trans hh
  have hExt : (∑ L∈S,agg loss L)≤2*((n:ℝ)^(-9/4:ℝ)+(n:ℝ)^(-W)) := by
    have hx := hOuter T v a c (2*q) (by omega)
      (fun k y=>nativeConeCanonicalHorizons roots t v y.val.val)
    have hR (k : Fin (2*q)) : (if 3≤k.val+1 then ∑ y : V (k.val+1),
          (actualNativeLongEffectivePrefixMass n T (k.val+1) v y.val.val
            (canonicalNativeLongOrdinaryCfg n T (k.val+1) v y.val.val
              (nativeConeCanonicalHorizons roots t v y.val.val))+
          actualNativeLongNamedEffectivePrefixMass n T (k.val+1) v y.val.val
            (canonicalNativeLongNamedCfg n T (k.val+1) v y.val.val
              (nativeConeCanonicalHorizons roots t v y.val.val)))
        else 0)=agg loss (k.val+1) := by
      unfold agg
      split
      · apply Finset.sum_congr rfl
        intro y _
        unfold actualNativeLongEffectivePrefixMass actualNativeLongNamedEffectivePrefixMass
        simp only [loss,nativeConeCanonicalExterior,←Finset.sum_add_distrib,←mul_add]
        rfl
      · rfl
    rw [Finset.sum_congr rfl (fun k _=>hR k),Fin.sum_univ_eq_sum_range
      (fun i=>agg loss (i+1))] at hx
    unfold S
    rw [Finset.sum_range_succ',show agg loss 0=0 by norm_num [agg],add_zero]
    exact hx
  have hSum := Finset.sum_le_sum (s:=S) hPoint
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at hSum
  have hFinal := add_le_add (mul_le_mul_of_nonneg_left hExt (by norm_num : (0:ℝ)≤1/2)) hTail
  exact hSum.trans (hFinal.trans_eq (by ring))

end
end JSP960.TrueFourCycle
