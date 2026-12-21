module

public import TrueFourCycleHigherOffSelectedPlanReplay
public import TrueFourCycleHigherOffDensityGuard
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open JSP960.BookJointSurvival.FirstRead JSP960.BookSingleSurvival.Continuous JSP960.CodegreeMomentAssembly
open scoped ENNReal
open scoped BigOperators Classical
noncomputable section

/-- Single actual lowest-root swap plus two-excess cone accounting.
The centered joint score is first transported, not conditioned on a
good exposure. The entire clock-guard failure remains a separate
charge on the same product tape. -/
theorem higher_off_rank_cell_abs_le_bad_clock_mass
    {I R : Type*} [Fintype I] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (D : OutcomeLaw R) (x : R→Fin 4→ℝ) (S : Finset (Fin 4))
    (f : (I→ℝ)→ℝ)
    (hRank : suffixCenteredMoment D x S = ∫ y,f y ∂(Measure.pi (fun _ : I=>ν)))
    (hIntegrable : Integrable f (Measure.pi (fun _ : I=>ν)))
    (hAbs : ∀ y,|f y|≤1)
    (low rawBad excessTwo : Set (I→ℝ)) (hLow : MeasurableSet low)
    (hCover : lowᶜ⊆rawBad ∪ excessTwo)
    (plan : (I→ℝ)→Equiv.Perm I)
    (hPlanMeas : ∀ e,MeasurableSet {x | plan x=e})
    (hPlanInv : ∀ x,Function.Involutive (plan x))
    (hStable : ∀ x,plan (readPerm (plan x) x)=plan x)
    (hGate : ∀ x,readPerm (plan x) x∈low ↔ x∈low)
    (hNeg : ∀ x∈low,f (readPerm (plan x) x)=-f x) :
    |suffixCenteredMoment D x S| ≤
      (Measure.pi (fun _ : I=>ν) rawBad).toReal+
      (Measure.pi (fun _ : I=>ν) excessTwo).toReal := by
  let μ : Measure (I→ℝ) := Measure.pi (fun _ : I=>ν)
  letI : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hCancel := higher_off_adaptive_clock_swap_cancels_low ν plan low f hPlanMeas
    hPlanInv hStable hGate hNeg
  have hDebt := higher_off_absolute_integral_after_low_swap μ low hLow f
    hIntegrable hAbs hCancel
  rw [hRank]
  exact hDebt.trans (by
    have hMass := (measure_mono hCover).trans (measure_union_le (μ:=μ) rawBad excessTwo)
    have hTone : μ rawBad+μ excessTwo≠⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩
    exact (ENNReal.toReal_mono hTone hMass).trans_eq
      (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)))

/-- The same q_H enters the passive factor and the rank endpoint.
No torquing the center after cancellation. -/
theorem higher_off_same_q_sector_mul_debt {R : Type*} (D : OutcomeLaw R)
    (x : R→Fin 4→ℝ) (active live : Finset (Fin 4)) (q_H B : ℝ)
    (hq : 0≤q_H ∧ q_H≤1)
    (hM : ∀ i,0≤suffixMarginal D x i ∧ suffixMarginal D x i≤1)
    (hAbsent : ∀ i∉live,∀ w,x w i=0)
    (hDebt : |suffixCenteredMoment D x active|≤B) :
    |suffixPartitionContribution D x q_H active|≤B*q_H^((activeᶜ\live).card) := by
  unfold suffixPartitionContribution
  rw [abs_mul]
  exact mul_le_mul hDebt (higher_off_passive_product_bound D x active live q_H hq hM hAbsent)
    (abs_nonneg _) ((abs_nonneg _).trans hDebt)

#print axioms higher_off_rank_cell_abs_le_bad_clock_mass
#print axioms higher_off_same_q_sector_mul_debt
end
end JSP960.TrueFourCycle
