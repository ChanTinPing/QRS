module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedShortLongNorm
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedPositiveLengthFold
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

/-- Final bookkeeping for the common-law matrix. The inputs are five
distinct nonnegative costs; only the first depends on the unrestricted
signed propagator. Charge the repeated and chorded words once each. -/
theorem effective_proxy_signed_common_total_norm {V K : Type*} [Fintype V]
    (I : V → Type*) [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
    (S : Finset K) (M F H U : ∀ v,Matrix (I v) (I v) ℝ)
    (A C : K → ∀ v,Matrix (I v) (I v) ℝ)
    (Rep Chord : K → V → ℝ) (bA bC bR bD : K → ℝ) (bU : ℝ)
    (hM : ∀ v x y,0 ≤ M v x y)
    (hSplit : (∑ v,effectiveOccupiedAbs (M v) (F v)) ≤
      (∑ v,effectiveOccupiedAbs (M v) (∑ L∈S,A L v)) +
      (∑ v,effectiveOccupiedAbs (M v) (H v)) +
      (∑ v,effectiveOccupiedAbs (M v) (∑ L∈S,C L v)))
    (hCorrection : ∀ v,effectiveOccupiedAbs (M v) (H v) ≤
      effectiveOccupiedAbs (M v) (U v) + (∑ L∈S,Rep L v) + (∑ L∈S,Chord L v))
    (hU : (∑ v,effectiveOccupiedAbs (M v) (U v)) ≤ bU)
    (hA : ∀ L∈S,(∑ v,effectiveOccupiedAbs (M v) (A L v)) ≤ bA L)
    (hC : ∀ L∈S,(∑ v,effectiveOccupiedAbs (M v) (C L v)) ≤ bC L)
    (hR : ∀ L∈S,(∑ v,Rep L v) ≤ bR L)
    (hD : ∀ L∈S,(∑ v,Chord L v) ≤ bD L) :
    (∑ v,effectiveOccupiedAbs (M v) (F v)) ≤
      bU + (∑ L∈S,bA L) + (∑ L∈S,bC L) + (∑ L∈S,bR L) + (∑ L∈S,bD L) := by
  classical
  have HA := effective_proxy_signed_positive_length_fold I M hM S A bA hA
  have HC := effective_proxy_signed_positive_length_fold I M hM S C bC hC
  have HR : (∑ v,∑ L∈S,Rep L v) ≤ ∑ L∈S,bR L := by
    rw [sum_comm]
    exact sum_le_sum hR
  have HD : (∑ v,∑ L∈S,Chord L v) ≤ ∑ L∈S,bD L := by
    rw [sum_comm]
    exact sum_le_sum hD
  have HH := sum_le_sum (fun v (_ : v ∈ (univ : Finset V)) => hCorrection v)
  simp only [sum_add_distrib] at HH
  linarith only [hSplit,HA,HC,HR,HD,HH,hU]

#print axioms effective_proxy_signed_common_total_norm
end
end JSP960.TrueFourCycle
