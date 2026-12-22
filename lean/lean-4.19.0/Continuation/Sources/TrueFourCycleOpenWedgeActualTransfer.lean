module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeCutCostExpected
public import TrueFourCycleOpenWedgeCanonicalAnchored
@[expose] public section

/-! Genuine adjacent covariance to the heterogeneous effective
open-path roster, for one fixed named wedge. The absolute loss is
averaged on the accepted prefix before any signed Gram contraction. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Filter MeasureTheory
open scoped BigOperators Topology
noncomputable section
local instance (n L v a c : ℕ) : Fintype (ValidAnchoredInitialLink n L v a c) := Fintype.ofFinite _

def nativeOpenWedgeEffectiveAtPrefix (n : ℕ) (T : Offer) (v a c : ℕ)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  ∑ L∈Finset.range (2*nativeTerminalDepth n+1),if 2≤L then
    ∑ x : ValidAnchoredInitialLink n L v a c,
      nativeOpenWedgeCanonicalEffectiveCell n T v x.val.val roots t h else 0

set_option maxHeartbeats 20000000 in
theorem eventually_genuine_open_wedge_to_effective_actual_roster (W : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (v a c : ℕ)
      (_hvA : v≠a) (_hvC : v≠c) (_haC : a≠c) (_hT : faceVerts T={v,a,c})
      (_hBound : (edge a c).2<n)
      (roots : Fin 3→{e // e∈faceEdges T}) (_hRoots : Function.Injective roots)
      (_h0 : (roots 0).val=edge v a) (_h1 : (roots 1).val=edge v c) (_h2 : (roots 2).val=edge a c)
      (t : Fin 3→ℝ), (∀ j,t j≤1) →
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      (∑ h∈Q.outcomes,Q.weight h*|nativeOpenWedgeCovarianceAtPrefix n T v a c t h-
        nativeOpenWedgeEffectiveAtPrefix n T v a c roots t h|)≤
        24*(n:ℝ)^(-7/4:ℝ)+6*(n:ℝ)^(-W) := by
  classical
  filter_upwards [eventually_open_wedge_actual_to_anchored_owner,
    eventually_native_open_wedge_cut_cost_expected,
    eventually_native_canonical_anchored_open_wedge_transfer W] with n hTrue hCut hEff
  intro T v a c hvA hvC haC hT hBound roots hRoots h0 h1 h2 t ht Q
  let S := Finset.range (2*nativeTerminalDepth n+1)
  let V (L : ℕ) := ValidAnchoredInitialLink n L v a c
  let own (L : ℕ) (x : V L) h := nativeOpenWedgeCanonicalOwnCell n T v x.val.val roots t h
  let eff (L : ℕ) (x : V L) h := nativeOpenWedgeCanonicalEffectiveCell n T v x.val.val roots t h
  let mid (h : PrefixTrace (lowerCommonSteps n)) := ∑ L∈S,∑ x : V L,own L x h
  let D (h : PrefixTrace (lowerCommonSteps n)) := ∑ L∈S,
    if 2≤L then ∑ x : V L,|own L x h-eff L x h| else 0
  have hSmall (h) : |nativeOpenWedgeCovarianceAtPrefix n T v a c t h-mid h|≤
      nativeOpenWedgeCutCostAtPrefix n T (edge a c) roots t h :=
    hTrue T v a c hvA hvC haC hT hBound roots hRoots h0 h1 h2 t h ht
  have hLocal (h) : |mid h-nativeOpenWedgeEffectiveAtPrefix n T v a c roots t h|≤D h := by
    unfold mid nativeOpenWedgeEffectiveAtPrefix D
    rw [←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun L _=>?_))
    by_cases hLen : 2≤L
    · rw [ite_eq_left hLen,ite_eq_left hLen,←Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs ..
    · rw [ite_eq_right hLen,ite_eq_right hLen,sub_zero]
      have hZ (x : V L) : own L x h=0 :=
        native_open_wedge_cell_not_valid_zero n T v x.val.val roots t h (fun h=>hLen h.1)
      simp only [hZ,Finset.sum_const_zero,abs_zero,le_refl]
  have hD : (∑ h∈Q.outcomes,Q.weight h*D h)≤
      (n:ℝ)^(-7/4:ℝ)+6*(n:ℝ)^(-W) := by
    unfold D
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine le_trans ?_ (hEff T v a c roots t h0 h1 h2 ht)
    refine Finset.sum_le_sum (fun L _=>?_ )
    by_cases hL : 2≤L
    · simp only [ite_eq_left hL,Finset.mul_sum]
      exact (Finset.sum_comm (s:=Q.outcomes)).le
    · simp only [ite_eq_right hL,mul_zero,Finset.sum_const_zero,le_refl]
  have hc : (edge a c).1<(edge a c).2 := by
    unfold edge
    rcases lt_or_gt_of_ne haC with h|h
    · simpa only [min_eq_left h.le,max_eq_right h.le] using h
    · simpa only [min_eq_right h.le,max_eq_left h.le] using h
  have hLoss := hCut T (edge a c) hc hBound roots t
  have hPoint (h) : |nativeOpenWedgeCovarianceAtPrefix n T v a c t h-
        nativeOpenWedgeEffectiveAtPrefix n T v a c roots t h|≤
      nativeOpenWedgeCutCostAtPrefix n T (edge a c) roots t h+D h := by
    have ha := abs_add_le (nativeOpenWedgeCovarianceAtPrefix n T v a c t h-mid h)
      (mid h-nativeOpenWedgeEffectiveAtPrefix n T v a c roots t h)
    rw [sub_add_sub_cancel] at ha
    exact ha.trans (add_le_add (hSmall h) (hLocal h))
  refine (Finset.sum_le_sum fun h hh=>mul_le_mul_of_nonneg_left (hPoint h) (Q.weight_nonneg h hh)).trans ?_
  simp only [mul_add,Finset.sum_add_distrib]
  linarith only [hD,hLoss]

end
end JSP960.TrueFourCycle
