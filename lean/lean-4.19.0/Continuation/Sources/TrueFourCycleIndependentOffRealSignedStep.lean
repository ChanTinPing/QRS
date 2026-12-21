module

public import TrueFourCycleIndependentOffSignedPathLedger
public import BookJointSurvivalPhysicalInvocation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import RemovalTerminalLawEarlyTracking
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped BigOperators Classical
noncomputable section

/-- The triangle denominator is the cardinality of the literal live roster
at the pre-state. The first-jet identity is addressed before any sector
majorization; taking absolutes before this deletion would lose it. -/
theorem off_real_triangle_signed_step
    {I K : Type*} (T : Finset Offer) (G : Graph)
    (E : Finset I) (sectors : Finset K)
    (V : Graph → ℝ) (Q : Graph → I → ℝ) (post : Offer → Graph)
    (grad : I → ℝ) (first : Offer → I → ℝ)
    (sigma : K → I → ℝ) (rem : Offer → ℝ)
    (hTaylor : ∀ t ∈ liveProposals T G,
      V (post t)-V G = (∑ e∈E,grad e*(Q (post t) e-Q G e))+rem t)
    (hFirst : ∀ e∈E, ∑ t∈liveProposals T G,first t e=0)
    (hSector : ∀ e∈E,
      (∑ t∈liveProposals T G,(Q (post t) e-Q G e-first t e)) =
        ∑ k∈sectors,sigma k e) :
    ((∑ t∈liveProposals T G,(V (post t)-V G)) : ℝ) / (liveProposals T G).card =
      ((∑ k∈sectors,∑ e∈E,grad e*sigma k e)+(∑ t∈liveProposals T G,rem t)) /
        (liveProposals T G).card := by
  let U := liveProposals T G
  have hSum (e : I) (he : e∈E) :
      (∑ t∈U,(Q (post t) e-Q G e))=∑ k∈sectors,sigma k e := by
    have hs := hSector e he
    change (∑ t∈U,((Q (post t) e-Q G e)-first t e))=_ at hs
    rw [Finset.sum_sub_distrib,show (∑ t∈U,first t e)=0 from hFirst e he,sub_zero] at hs
    exact hs
  have hNum :
      (∑ t∈U,(V (post t)-V G)) =
        (∑ k∈sectors,∑ e∈E,grad e*sigma k e)+(∑ t∈U,rem t) := by
    calc
      _ = ∑ t∈U,((∑ e∈E,grad e*(Q (post t) e-Q G e))+rem t) :=
        Finset.sum_congr rfl hTaylor
      _ = (∑ e∈E,grad e*(∑ t∈U,(Q (post t) e-Q G e)))+(∑ t∈U,rem t) := by
        rw [Finset.sum_add_distrib,Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = (∑ e∈E,grad e*(∑ k∈sectors,sigma k e))+(∑ t∈U,rem t) := by
        congr 1
        exact Finset.sum_congr rfl (fun e he=>congrArg (grad e * ·) (hSum e he))
      _ = _ := by simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  exact congrArg (fun y : ℝ => y/(U.card:ℝ)) hNum

end
end JSP960.TrueFourCycle
