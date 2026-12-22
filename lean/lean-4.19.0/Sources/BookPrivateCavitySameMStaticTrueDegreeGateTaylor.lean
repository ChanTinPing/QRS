module

public import BookPrivateCavitySameMStaticTrueDegreeGatePolynomial
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory
open scoped Interval BigOperators Classical
noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- Exact positive-time curvature integral for finite independent
zero-time gates. The integrated derivative cancels without a numerical
approximation to the remainder. -/
theorem degree_gate_taylor (q : Finset ι→ℝ) (A : List ι) (S : Finset ι) :
    (∫ a in (0:ℝ)..1,(1-a)*degreeGateCurv q A S a)=
      q (S∪A.toFinset)-q S-(A.map fun x=>q (insert x S)-q S).sum := by
  have hDeriv (a : ℝ) : HasDerivAt
      (fun a=>degreeGateMean q A S a+(1-a)*degreeGateSlope q A S a)
      ((1-a)*degreeGateCurv q A S a) a := by
    have h := (degree_gate_mean_hasDerivAt q A S a).add
      (((hasDerivAt_id a).const_sub (1:ℝ)).mul (degree_gate_slope_hasDerivAt q A S a))
    convert h using 1
    · rfl
    simp only [id_eq]
    ring
  have hC : Continuous (fun a:ℝ=>(1-a)*degreeGateCurv q A S a) :=
    ((continuous_const (y:=(1:ℝ))).sub continuous_id).mul (degree_gate_curv_continuous q A S)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _=>hDeriv a) (hC.intervalIntegrable _ _)]
  rw [degree_gate_mean_one,degree_gate_mean_zero,degree_gate_slope_zero]
  ring

theorem degree_gate_taylor_grouped {T : Type*} (L : Finset T) (A : T→List ι)
    (q : Finset ι→ℝ) (hCancel : (∑ t∈L,((A t).map fun x=>q {x}-q ∅).sum)=0) :
    (∑ t∈L, (q (A t).toFinset-q ∅)) =
      ∑ t∈L,∫ a in (0:ℝ)..1,(1-a)*degreeGateCurv q (A t) ∅ a := by
  have hEq (t : T) :
      (∫ a in (0:ℝ)..1,(1-a)*degreeGateCurv q (A t) ∅ a)=
        (q (A t).toFinset-q ∅)-((A t).map fun x=>q {x}-q ∅).sum := by
    simpa only [empty_union] using! degree_gate_taylor q (A t) ∅
  rw [sum_congr rfl (fun t _=>hEq t)]
  simp only [sum_sub_distrib,hCancel,sub_zero]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
