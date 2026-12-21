module

-- Unverified source: final finite same-center ledger, conditional on explicit sector bills.
public import TrueFourCycleIndependentTwoSidedNaturalOn
public import TrueFourCycleIndependentSectorJoin
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators
noncomputable section

theorem native_independent_on_matrix_to_off_debt (n : ℕ)
    (h : PrefixTrace (lowerCommonSteps n)) (p : ℝ) :
    let g := rawProxyHost n h
    |8*signedC4 (nativeIndependentOnMatrix n h p)-
      cycleFold (nativeRimIndependentOff (n:=n) (physicalCompleteOffers n) g p)|≤
        nativeDirectLiteralProductDebt n p h := by
  intro g
  rw [native_independent_on_matches_natural_cyclefold]
  exact native_independent_intervention_le_literal_debt n h p

theorem native_c4_same_center_four_sector_reduction (n : ℕ)
    (h : PrefixTrace (lowerCommonSteps n)) (p J B : ℝ)
    (hG : Canonical (rawProxyHost n h))
    (hB : |signedC4 (nativeIndependentOnMatrix n h p)-J|≤B) :
    let T := physicalCompleteOffers n
    let g := rawProxyHost n h
    let R := cycleFold (nativeRimRestoreTerm (n:=n) T g p)
    let A := cycleFold (nativeRimAdjacentOff (n:=n) T g p)
    let H := cycleFold (nativeRimHigherOff (n:=n) T g p)
    |8*nativeTerminalC4Mean n T g p-(R+8*J)|≤
      |A|+|H|+nativeDirectLiteralProductDebt n p h+8*B := by
  intro T g R A H
  let O := cycleFold (nativeRimIndependentOff (n:=n) T g p)
  let M := signedC4 (nativeIndependentOnMatrix n h p)
  let S := nativeTerminalC4Mean n T g p
  have hC : 8*S=R+O+A+H := true_c4_mean_rim_restore_and_exterior n T g p hG
  have hD : |O-8*M|≤nativeDirectLiteralProductDebt n p h := by
    rw [abs_sub_comm]
    exact native_independent_on_matrix_to_off_debt n h p
  have hS : |8*(M-J)|≤8*B := by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤8 by norm_num)]
    exact mul_le_mul_of_nonneg_left hB (by norm_num)
  change |8*S-(R+8*J)|≤_
  rw [hC,show R+O+A+H-(R+8*J)=((A+H)+(O-8*M))+8*(M-J) by ring]
  refine (abs_add_le _ _).trans ?_
  exact add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hD)) hS

#print axioms native_c4_same_center_four_sector_reduction
end
end JSP960.TrueFourCycle
