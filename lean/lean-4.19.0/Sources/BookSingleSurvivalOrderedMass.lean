module

public import PriorityClockLaw
public import Mathlib.MeasureTheory.Measure.WithDensity
@[expose] public section

/-!
# Weighted priority order on one or three chains

An off-pattern survival factor times a clock's law is a finite measure,
not a probability. Normalizing it, invoking the existing atomless rank
law, and restoring its total mass gives exactly the factorial time
simplex factor. Separate chains use independent coordinates. This file
does not prove the off-pattern factor itself.
-/

namespace JSP960.BookSingleSurvival.OrderedMass

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

/-- One prescribed strict order in independent identical finite atomless
weighted clocks has mass m^j / j!, with m the one-clock mass. -/
theorem finite_measure_chamber
    (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν] (h0 : ν univ ≠ 0) (j : Nat) :
    Measure.pi (fun _ : Fin j => ν) (PriorityClockLaw.chamber (Equiv.refl (Fin j))) =
      ν univ ^ j * (j.factorial : ℝ≥0∞)⁻¹ := by
  classical
  let m := ν univ
  let μ : Measure ℝ := m⁻¹ • ν
  have ht : m ≠ ∞ := measure_ne_top ν univ
  let : IsProbabilityMeasure μ := ⟨by
    change (m⁻¹ • ν) univ = 1
    rw [smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel h0 ht]⟩
  let : NullSingletonClass μ := ⟨fun x => by
    change (m⁻¹ • ν) ({x} : Set ℝ) = 0
    rw [smul_apply, smul_eq_mul,
      measure_singleton, mul_zero]⟩
  have hscale : m • μ = ν := by
    change m • (m⁻¹ • ν) = ν
    rw [smul_smul, ENNReal.mul_inv_cancel h0 ht, one_smul]
  have hpi : Measure.pi (fun _ : Fin j => ν) =
      (m ^ j) • PriorityClockLaw.clockMeasure (I := Fin j) μ := by
    apply Measure.pi_eq
    intro s _
    rw [smul_apply, PriorityClockLaw.clockMeasure, Measure.pi_pi, smul_eq_mul]
    have hm : (∏ _ : Fin j, m) = m ^ j := by simp
    rw [← hm, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    change (m • μ) (s i) = ν (s i)
    rw [hscale]
  rw [hpi, smul_apply, smul_eq_mul, PriorityClockLaw.uniform_rank]

/-- Applying a one-clock survival density leaves the order factor intact.
The input I is the unnormalized one-clock integral. -/
theorem density_chamber (μ : Measure ℝ) [NullSingletonClass μ] (f : ℝ → ℝ≥0∞)
    (hfin : (∫⁻ x, f x ∂μ) < ∞) (hnz : (∫⁻ x, f x ∂μ) ≠ 0) (j : Nat) :
    Measure.pi (fun _ : Fin j => μ.withDensity f)
      (PriorityClockLaw.chamber (Equiv.refl (Fin j))) =
    (∫⁻ x, f x ∂μ) ^ j * (j.factorial : ℝ≥0∞)⁻¹ := by
  let ν := μ.withDensity f
  have hm : ν univ = ∫⁻ x, f x ∂μ := by
    rw [show ν = μ.withDensity f from rfl, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  let : IsFiniteMeasure ν := ⟨hm.symm ▸ hfin⟩
  let : NullSingletonClass ν := ⟨fun x => withDensity_absolutelyContinuous μ f (measure_singleton x)⟩
  simpa only [hm] using finite_measure_chamber ν (hm.symm ▸ hnz) j

/-- A stem and two arms on disjoint clock coordinates contribute exactly
the product of the clock masses and the three reciprocal factorials.
Zero-length chains are allowed. -/
theorem three_independent_chambers
    (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν] (h0 : ν univ ≠ 0)
    (a b c : Nat) :
    ((Measure.pi (fun _ : Fin a => ν)).prod (Measure.pi (fun _ : Fin b => ν))).prod
      (Measure.pi (fun _ : Fin c => ν))
      ((PriorityClockLaw.chamber (Equiv.refl (Fin a)) ×ˢ
        PriorityClockLaw.chamber (Equiv.refl (Fin b))) ×ˢ
        PriorityClockLaw.chamber (Equiv.refl (Fin c))) =
      ν univ ^ (a + b + c) *
        ((a.factorial : ℝ≥0∞)⁻¹ * (b.factorial : ℝ≥0∞)⁻¹ * (c.factorial : ℝ≥0∞)⁻¹) := by
  rw [Measure.prod_prod, Measure.prod_prod,
      finite_measure_chamber ν h0 a, finite_measure_chamber ν h0 b,
      finite_measure_chamber ν h0 c, pow_add, pow_add]
  ac_rfl

end

end JSP960.BookSingleSurvival.OrderedMass
