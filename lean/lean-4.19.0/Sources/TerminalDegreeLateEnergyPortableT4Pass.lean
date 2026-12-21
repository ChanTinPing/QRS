module

public import TerminalDegreeLateEnergyPortableT4Guard
public import TerminalDegreeLateEnergyPortableT4Quantitative
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter Finset JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival
open PrefixMixture PrefixExpectation IntegerCut AnnealFixed FirstMoment
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly
open scoped Topology Classical
noncomputable section

theorem t4_portable_reciprocal_good_pass (M j : ℕ) (hM : 3≤M) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,1-5*(n:ℝ)^(-q) ≤ guardedSeedSurvival (physicalCompleteOffers n) ∅
      (lateDegreePortableGuard (1/(M:ℝ)) (1/(96*(M:ℝ))) j n)
      (actualCut (1/(M:ℝ)) n) 0 (physicalCompleteGraph n) := by
  classical
  filter_upwards [late_degree_reciprocal_actual_full_guard_tail M j hM q hq] with n h
  let good := lateDegreePortableGuard (1/(M:ℝ)) (1/(96*(M:ℝ))) j n
  let g := physicalCompleteGraph n
  let H := actualCut (1/(M:ℝ)) n
  let T := physicalCompleteOffers n
  let E (w : PrefixTrace H) := decide (traceGood good 0 g w)
  have hC := actual_gate_probability_complement (prefixLaw T H g) E
  have hBad : prob (prefixLaw T H g) (fun w=> !E w) ≤ 4*(n:ℝ)^(-q) := by
    have he : (fun w => !E w)=(fun w => decide (¬traceGood good 0 g w)) := by
      funext w
      by_cases hw : traceGood good 0 g w <;> simp [E,hw]
    rw [he]
    exact h
  have hEq : guardedSeedSurvival T ∅ good H 0 g = prob (prefixLaw T H g) E := by
    rw [←t4_unit_prefix_equality]
    change prefixValue T good (fun _=>1) H 0 g=_
    rw [prefixValue_eq_mixed_expectation]
    unfold prob mean
    apply sum_congr rfl
    intro w _
    by_cases hw : traceGood good 0 g w <;> simp [E,hw,bit]
  change 1-5*(n:ℝ)^(-q) ≤ guardedSeedSurvival T ∅ good H 0 g
  rw [hEq]
  linarith only [hBad,hC,Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (-q)]

#print axioms t4_portable_reciprocal_good_pass
end
end JSP960.BookPrivateCavity.SameM
