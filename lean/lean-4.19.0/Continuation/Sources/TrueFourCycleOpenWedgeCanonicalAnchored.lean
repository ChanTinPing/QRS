module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeCanonicalCell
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
theorem eventually_native_canonical_anchored_open_wedge_transfer (W : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (v a c : ℕ) (roots : Fin 3→{e // e∈faceEdges T})
      (t : Fin 3→ℝ),
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      let q := nativeTerminalDepth n
      (roots 0).val=edge v a → (roots 1).val=edge v c → (roots 2).val=edge a c →
      (∀ j,t j≤1) →
      (∑ L∈Finset.range (2*q+1),if 2≤L then
        ∑ y : ValidAnchoredInitialLink n L v a c,
          ∑ h∈Q.outcomes,Q.weight h*
            |nativeOpenWedgeCanonicalOwnCell n T v y.val.val roots t h-
              nativeOpenWedgeCanonicalEffectiveCell n T v y.val.val roots t h|
        else 0)≤(n:ℝ)^(-7/4:ℝ)+6*(n:ℝ)^(-W) := by
  classical
  filter_upwards [eventually_native_open_wedge_exterior_full_stopped_ordinary_sum W,
    eventually_native_open_wedge_exterior_full_stopped_named_sum W,
    eventually_native_anchored_open_wedge_cell_cost_annealed W,eventually_actual_native_open_wedge_canonical_cell]
    with n hOrd hNamed hDepth hCell
  intro T v a c roots t Q q h0 h1 h2 ht
  let V (L : ℕ) := ValidAnchoredInitialLink n L v a c
  let loss (L : ℕ) (y : V L) (h : PrefixTrace (lowerCommonSteps n)) :=
    nativeOpenWedgeCanonicalExterior n T v y.val.val t h
  let cost (L : ℕ) (y : V L) (h : PrefixTrace (lowerCommonSteps n)) :=
    nativeOpenWedgeCanonicalTail n v y.val.val h
  let err (L : ℕ) (y : V L) (h : PrefixTrace (lowerCommonSteps n)) :=
    nativeOpenWedgeCanonicalOwnCell n T v y.val.val roots t h-
      nativeOpenWedgeCanonicalEffectiveCell n T v y.val.val roots t h
  let agg (E : (L : ℕ)→V L→PrefixTrace (lowerCommonSteps n)→ℝ) (L : ℕ) :=
    if 2≤L then ∑ y : V L,∑ h∈Q.outcomes,Q.weight h*E L y h else 0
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
              (hCell T L v y.val.val roots t h y.val.property.2.2 hLq
                (by simpa only [coneSpoke,y.val.property.1] using h0)
                (by simpa only [coneSpoke,y.val.property.2.1] using h1)
                (by simpa only [conePathClosure,y.val.property.1,y.val.property.2.1] using h2)
                ht) (Q.weight_nonneg h hh)))
        _=_ := by simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]
    next hNot => simp only [if_neg hNot,mul_zero,zero_add,le_refl]
  have hTail : (∑ L∈S,agg cost L)≤5*(n:ℝ)^(-W) := by
    have hh := hDepth v a c cost (fun L _ _ y h=>by
      have hp := native_open_wedge_canonical_tail_nonneg n v y.val.val h
      rw [abs_of_nonneg (show 0≤cost L y h from hp)]
      rfl)
    have hpt (L : ℕ) : (if 2≤L then ∑ y : V L,
        ∑ h∈Q.outcomes,Q.weight h*|cost L y h| else 0)=agg cost L := by
      unfold agg
      by_cases h : 2≤L
      · simp only [if_pos h]
        exact Finset.sum_congr rfl (fun y _=>Finset.sum_congr rfl (fun x _=>by
          rw [abs_of_nonneg (show 0≤cost L y x from native_open_wedge_canonical_tail_nonneg n v y.val.val x)]))
      · simp only [if_neg h]
    exact (Finset.sum_congr rfl (fun L _=>(hpt L).symm)).le.trans hh
  have hExt : (∑ L∈S,agg loss L)≤2*((n:ℝ)^(-7/4:ℝ)+(n:ℝ)^(-W)) := by
    let oc (k : Fin (2*q)) (y : V (k.val+1)) :=
      canonicalNativeOpenWedgeOrdinaryCfg n T (k.val+1) v y.val.val t
    let nc (k : Fin (2*q)) (y : V (k.val+1)) :=
      canonicalNativeOpenWedgeNamedCfg n T (k.val+1) v y.val.val t
    have ho := hOrd T v a c (2*q) (by omega) oc
    have hn := hNamed T v a c (2*q) (by omega) nc
    have hx := add_le_add ho hn
    rw [←Finset.sum_add_distrib] at hx
    have hJoin (k : Fin (2*q)) :
        ((if 2≤k.val+1 then ∑ y : V (k.val+1),
            nativeOpenWedgeFullOrdinaryPrefixMass n T (k.val+1) v y.val.val (oc k y) else 0)+
          (if 2≤k.val+1 then ∑ y : V (k.val+1),
            nativeOpenWedgeFullNamedPrefixMass n T (k.val+1) v y.val.val (nc k y) else 0)) =
        (if 2≤k.val+1 then ∑ y : V (k.val+1),
          (nativeOpenWedgeFullOrdinaryPrefixMass n T (k.val+1) v y.val.val (oc k y)+
          nativeOpenWedgeFullNamedPrefixMass n T (k.val+1) v y.val.val (nc k y)) else 0) := by
      by_cases hk : 2≤k.val+1
      · simp only [if_pos hk,Finset.sum_add_distrib]
      · simp only [if_neg hk,zero_add]
    rw [Finset.sum_congr rfl (fun k _=>hJoin k)] at hx
    have hR (k : Fin (2*q)) : (if 2≤k.val+1 then ∑ y : V (k.val+1),
          (nativeOpenWedgeFullOrdinaryPrefixMass n T (k.val+1) v y.val.val (oc k y)+
           nativeOpenWedgeFullNamedPrefixMass n T (k.val+1) v y.val.val (nc k y))
        else 0)=agg loss (k.val+1) := by
      unfold agg
      by_cases hk : 2≤k.val+1
      · simp only [if_pos hk]
        apply Finset.sum_congr rfl
        intro y _
        unfold nativeOpenWedgeFullOrdinaryPrefixMass nativeOpenWedgeFullNamedPrefixMass
        simp only [oc,nc,loss,nativeOpenWedgeCanonicalExterior,←Finset.sum_add_distrib,←mul_add]
        rfl
      · simp only [if_neg hk]
    rw [Finset.sum_congr rfl (fun k _=>hR k),Fin.sum_univ_eq_sum_range
      (fun i=>agg loss (i+1))] at hx
    unfold S
    rw [Finset.sum_range_succ',show agg loss 0=0 by norm_num [agg],add_zero]
    exact hx.trans_eq (by ring)
  have hSum := Finset.sum_le_sum (s:=S) hPoint
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at hSum
  have hFinal := add_le_add (mul_le_mul_of_nonneg_left hExt (by norm_num : (0:ℝ)≤1/2)) hTail
  exact hSum.trans (hFinal.trans_eq (by ring))

end
end JSP960.TrueFourCycle
