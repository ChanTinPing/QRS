module

public import TrueFourCycleCanonicalNativeSeedSignedLoss
public import TrueFourCycleMarkedBraceCutoffMass
@[expose] public section

/-! Exact normalization between the physical three-root connected
moment and the two genuine, finite marked-brace sums. The second term
keeps the untouched root integrated on an independent array. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory
open scoped BigOperators
noncomputable section

theorem rootTripleConnected_eq_two_physical_braces {d : ℕ} {os : List Offer}
    (lab : Fin d ≃ OfferType os) (g : Graph) (e : Fin 3→Edge) (t : Fin 3→ℝ) :
    let F (j : Fin 3) := physicalRootFunction lab g (e j) (t j)
    let ν : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let B (i : Fin d) (u v w : Fin 3) := ∫ x,
      activePassiveBrace i (F u) (F v) (F w) (braceTape lab x) ∂ν
    rootTripleConnected clockMeasure (F 0) (F 1) (F 2) =
      (1/2:ℝ)*(∑ i : Fin d,(B i 0 1 2+(rootMean clockMeasure (F 0))*B i 1 2 2)) := by
  intro F ν B
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let be : (OfferType os×Fin 2→ℝ) ≃ᵐ RawTwoTape d :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin d×Bool => ℝ) (braceTapeEquiv lab).symm
  have hEq : (be : (OfferType os×Fin 2→ℝ)→RawTwoTape d) = braceTape lab := by
    funext x q
    let E := braceTapeEquiv lab
    have hh := Equiv.piCongrLeft_apply_apply (fun _ : Fin d×Bool => ℝ) E.symm x (E q)
    change be x (E.symm (E q)) = x (E q) at hh
    rwa [Equiv.symm_apply_apply] at hh
  have hB : MeasurePreserving be ν (PriorityClockLaw.clockMeasure clockMeasure) := by
    rw [hEq]
    exact braceTape_preserving lab clockMeasure
  have hTransport (f : RawTwoTape d→ℝ) :
      (∫ x,f x ∂(PriorityClockLaw.clockMeasure clockMeasure)) = ∫ x,f (braceTape lab x) ∂ν :=
    by simpa only [hEq] using (hB.integral_comp be.measurableEmbedding f).symm
  letI : IsProbabilityMeasure (PriorityClockLaw.clockMeasure (I:=Fin d) clockMeasure) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  letI : IsProbabilityMeasure (PriorityClockLaw.clockMeasure (I:=Fin d×Bool) clockMeasure) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  have hSecond (i : Fin d) :
      (∫ z, independentPassiveBrace i (F 0) (F 1) (F 2) z ∂
        ((PriorityClockLaw.clockMeasure clockMeasure : Measure (Fin d→ℝ)).prod
          (PriorityClockLaw.clockMeasure clockMeasure))) =
       (rootMean clockMeasure (F 0))*B i 1 2 2 := by
    unfold independentPassiveBrace
    have hh := integral_prod_mul (μ:=PriorityClockLaw.clockMeasure clockMeasure)
      (ν:=PriorityClockLaw.clockMeasure clockMeasure) (F 0)
      (fun x => leftDiff i (F 1) x * pivotDiff i (F 2) x)
    rw [hh]
    unfold B rootMean
    rw [hTransport]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x =>
      (repeat_boolean_passive_brace i (F 1) (F 2) (braceTape lab x)
        (fun y => by
          rcases physicalRootFunction_is_bit lab g (e 2) (t 2) y with h|h <;>
            change F 2 y= _ at h <;> rw [h] <;> norm_num)).symm)
  rw [physicalTripleConnected_eq_pivots]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hSecond,hTransport]

end
end JSP960.TrueFourCycle

