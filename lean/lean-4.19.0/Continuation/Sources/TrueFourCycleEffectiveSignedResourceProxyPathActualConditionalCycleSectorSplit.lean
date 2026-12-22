module

public import TrueFourCycleNormalizedSectorLedger
public import TrueFourCycleNaturalMeanDecomposition
public import TrueFourCycleEffectiveSignedResourceProxyPathActualConditionalCycleWhp
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Matrix
noncomputable section

/-- The remaining independent-OFF debt compares literal suffix
marginals under the two catalogues; the C4 tangent pays only the
unbanned independent product. Both terms use the same center. -/
def nativeC4DirectIndependentDebt (n : ℕ) (T : Finset Offer) (g : Graph) (p : ℝ) : ℝ :=
  cycleFold (nativeRimIndependentOff (n:=n) T g p) -
    cycleFold (nativeRimIndependentOn (n:=n) T g p)

theorem effective_proxy_independent_on_is_conditional_cycle
    (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) (q : ℝ) :
    cycleFold (nativeRimIndependentOn (n:=n) (physicalCompleteOffers n) (rawProxyHost n h) q) =
      8 * signedC4 (signedCenter (effectiveProxyActualConditionalMatrix n h) q) := by
  classical
  unfold cycleFold signedC4
  rw [show ∀ x : ℝ, 8*(x/8)=x by intro x; ring]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  by_cases H : distinctCycle a b c d
  · simp only [H,ite_eq_left]
    obtain ⟨hab,_,had,hbc,_,hcd⟩ := H
    let B := effectiveProxyActualConditionalMatrix n h
    let T := physicalCompleteOffers n
    let g := rawProxyHost n h
    have hm (u v : Fin n) (hne : u ≠ v) :
        B u v = mean (suffixLaw T g)
          (fun r => bit (decide (edge u.val v.val ∈ suffixTerminal T g r))) := by
      unfold B effectiveProxyActualConditionalMatrix
      simp only [ne_eq,hne,not_false_eq_true,true_and]
      apply congrArg (mean (suffixLaw T g))
      funext r
      change pind (edge u.val v.val ∈ suffixTerminal T g r) = bit (decide (edge u.val v.val ∈ suffixTerminal T g r))
      by_cases hp : edge u.val v.val ∈ suffixTerminal T g r <;>
        simp [pind,bit,hp]
    unfold nativeRimIndependentOn suffixMarginal cycleWeight
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_zero]
    simp only [nativeRimEdges, Matrix.cons_val_zero, Matrix.cons_val_succ, terminalRimReadout, mul_one]
    simp only [signedCenter,hab,hbc,hcd,had.symm,ite_false,sub_zero]
    change _=(B a b-q)*(B b c-q)*(B c d-q)*(B d a-q)
    rw [hm a b hab,hm b c hbc,hm c d hcd,hm d a had.symm]
    simp only [T,g,mul_assoc]
    congr
  · simp only [H,ite_false]

theorem effective_proxy_actual_natural_mean_four_sector
    (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) (q : ℝ)
    (hg : Canonical (rawProxyHost n h)) :
    let T := physicalCompleteOffers n
    let g := rawProxyHost n h
    8 * nativeTerminalC4Mean n T g q =
      cycleFold (nativeRimRestoreTerm (n:=n) T g q) +
      (nativeC4DirectIndependentDebt n T g q +
        8 * signedC4 (signedCenter (effectiveProxyActualConditionalMatrix n h) q)) +
      cycleFold (nativeRimAdjacentOff (n:=n) T g q) +
      cycleFold (nativeRimHigherOff (n:=n) T g q) := by
  intro T g
  have H := true_c4_mean_rim_restore_and_exterior n T g q hg
  have hI := effective_proxy_independent_on_is_conditional_cycle n h q
  change cycleFold (nativeRimIndependentOn (n:=n) T g q)=_ at hI
  unfold nativeC4DirectIndependentDebt
  linarith only [H,hI]

end
end JSP960.TrueFourCycle
