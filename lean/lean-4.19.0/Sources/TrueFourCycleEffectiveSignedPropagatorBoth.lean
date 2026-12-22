module

public import TrueFourCycleEffectiveSignedDuhamelEntries
public import TrueFourCycleEffectiveSignedVolterraRightColumn
public import TrueFourCycleEffectiveDuhamelOrdinaryStep
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Matrix NormedSpace
open scoped Interval
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1900000 in
theorem effective_signed_propagator_both (B : EffectiveEucEnd I) (W : ℝ→EffectiveEucEnd I)
    (hW : Continuous W) {C P δ a b : ℝ}
    (hC : 0≤C) (hCap : ∀ t,‖W t‖≤C) (hP : 0≤P) (hδ : 0≤δ) (hab : a≤b)
    (hFix : ∀ t∈Set.Icc 0 (b-a),effectiveTwoMarginals (exp ((-t) • B)) P)
    (hErr : ∀ t∈Set.Icc a b,effectiveTwoMarginals (W t-B) δ) :
    ∀ right : Bool,∀ t∈Set.Icc a b,
      effectiveTwoMarginals (effectiveOrderedEvolution right a W t) (P*Real.exp ((P*δ)*(t-a))) := by
  intro right
  let F := fun t : ℝ=>effectiveOperatorMatrix (exp ((-t) • B))
  let R := fun t=>effectiveOperatorMatrix (W t-B)
  let E := fun t=>effectiveOperatorMatrix (effectiveOrderedEvolution right a W t)
  let : NormedAlgebra ℚ (EffectiveEucEnd I) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hFc (i j : I) : Continuous (fun t=>F t i j) :=
    (effectiveOpEntryCLM i j).continuous.comp
      (exp_continuous.comp ((continuous_neg : Continuous (fun x : ℝ=> -x)).smul continuous_const))
  have hRc (i j : I) : Continuous (fun t=>R t i j) :=
    (effectiveOpEntryCLM i j).continuous.comp (hW.sub continuous_const)
  have hEc (i j : I) : Continuous (fun t=>E t i j) :=
    (effectiveOpEntryCLM i j).continuous.comp (continuous_iff_continuousAt.mpr
      fun t=>(effective_ordered_evolution_deriv right a W hW hC hCap t).continuousAt)
  have hD (t : ℝ) (i j : I) :
      E t i j=F (t-a) i j-(∫ s in a..t,if right then (E s*R s*F (t-s)) i j
        else (F (t-s)*R s*E s) i j) :=
    effective_fixed_signed_duhamel_entries B W hW hC hCap a t right i j
  have hFr t ht : ∀ i,rowAbs (F t) i≤P := (hFix t ht).1
  have hFj t ht : ∀ j,columnAbs (F t) j≤P := (hFix t ht).2
  have hRr t ht : ∀ i,rowAbs (R t) i≤δ := (hErr t ht).1
  have hRj t ht : ∀ j,columnAbs (R t) j≤δ := (hErr t ht).2
  cases right
  · have H t (_ : t∈Set.Icc a b) i j :
      E t i j=F (t-a) i j-(∫ s in a..t,(F (t-s)*R s*E s) i j) := by
      simpa only [Bool.false_eq_true,ite_false] using hD t i j
    intro t ht
    exact ⟨effective_nonauto_signed_left_row F R E hab hP hδ hFc hRc hEc hFr hRr H t ht,
      effective_nonauto_signed_column F R E hab hP hδ hFc hRc hEc hFj hRj H t ht⟩
  · have H t (_ : t∈Set.Icc a b) i j :
      E t i j=F (t-a) i j-(∫ s in a..t,(E s*R s*F (t-s)) i j) := by
      simpa only [ite_true] using hD t i j
    intro t ht
    exact ⟨effective_nonauto_signed_row F R E hab hP hδ hFc hRc hEc hFr hRr H t ht,
      effective_nonauto_signed_right_column F R E hab hP hδ hFc hRc hEc hFj hRj H t ht⟩

#print axioms effective_signed_propagator_both
end
end JSP960.TrueFourCycle
