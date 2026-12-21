module

public import SATEnergyBranchClock
public import SATEnergyMeasuredRelayRequest
@[expose] public section

/-!
# Actual finite-clock ties after integrating continuous bare fields

At a fixed testing clause the three bare branch laws are a product.
Compatibility selection is performed separately at each bare environment.
The first soft branch's own vacancy margin alone controls the denominator.
No conditioning on the selected history is followed by a resampling.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open MeasureTheory Filter Finset Response.ER

variable {J : Type} [Fintype J]

structure MeasuredClock (Ω : Type*) [MeasurableSpace Ω] (J : Type) [Fintype J] where
  record : Ω → BranchClock J
  measWeight : ∀ b, Measurable (fun s => (record s).w b)
  belowOne : ∀ s, branchFault (record s) < 1

namespace MeasuredClock
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (a : MeasuredClock A J) (b : MeasuredClock B J) (c : MeasuredClock C J)

def softAt {A : Type*} [MeasurableSpace A] (Q : MeasuredClock A J) (t : Option J) (s : A) :=
  (Q.record s).w (.inr t)
def quotient (t : Option J) (s : A) := a.softAt t s/(1-branchFault (a.record s))
def clauseTie (t : Option J) (p : A × (B × C)) :=
  a.softAt t p.1*b.softAt t p.2.1 / clauseZ (a.record p.1) (b.record p.2.1) (c.record p.2.2)

theorem softAt_le_soft (t : Option J) (s : A) : a.softAt t s ≤ branchSoft (a.record s) :=
  single_le_sum (fun i _ => (a.record s).nonneg (.inr i)) (mem_univ t)

theorem fieldTie_normalizer_pos (p : A × B × C) :
    0 < clauseZ (a.record p.1) (b.record p.2.1) (c.record p.2.2) :=
  (sub_pos.mpr (a.belowOne p.1)).trans_le (one_sub_fault_le_z ..)

theorem quotient_range (t : Option J) (s : A) : a.quotient t s ∈ Set.Icc 0 1 :=
  ⟨div_nonneg ((a.record s).nonneg _) (sub_pos.mpr (a.belowOne s)).le,
    (div_le_one (sub_pos.mpr (a.belowOne s))).mpr ((a.softAt_le_soft t s).trans (branchSoft_le _))⟩

theorem simple_range (t : Option J) (s : A) : a.softAt t s ∈ Set.Icc 0 1 := by
  have hh := (a.softAt_le_soft t s).trans (branchSoft_le (a.record s))
  exact ⟨(a.record s).nonneg _,hh.trans (sub_le_self _ ((a.record s).nonneg _))⟩

theorem clauseTie_le (t : Option J) (p : A × B × C) :
    a.clauseTie b c t p ≤ a.quotient t p.1*b.softAt t p.2.1 := by
  unfold clauseTie quotient
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg ((a.record p.1).nonneg _) ((b.record p.2.1).nonneg _))
    (sub_pos.mpr (a.belowOne p.1)) (one_sub_fault_le_z ..)

theorem clauseTie_range (t : Option J) (p : A × B × C) :
    a.clauseTie b c t p ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (mul_nonneg ((a.record p.1).nonneg _) ((b.record p.2.1).nonneg _))
    (a.fieldTie_normalizer_pos b c p).le,
  (a.clauseTie_le b c t p).trans ((mul_le_of_le_one_left (b.simple_range t p.2.1).1 (a.quotient_range t p.1).2).trans
    (b.simple_range t p.2.1).2)⟩

theorem measQuotient (t : Option J) : Measurable (a.quotient t) :=
  (a.measWeight (.inr t)).div (measurable_const.sub (a.measWeight (.inl false)))

theorem measClauseTie (t : Option J) : Measurable (a.clauseTie b c t) := by
  have h1 : Measurable (fun p : A × B × C => p.1) := measurable_fst
  have h2 : Measurable (fun p : A × B × C => p.2.1) := measurable_fst.comp measurable_snd
  have h3 : Measurable (fun p : A × B × C => p.2.2) := measurable_snd.comp measurable_snd
  exact (((a.measWeight (.inr t)).comp h1).mul ((b.measWeight (.inr t)).comp h2)).div
    (measurable_const.sub ((((a.measWeight (.inl false)).comp h1).mul
      ((b.measWeight (.inl false)).comp h2)).mul ((c.measWeight (.inl false)).comp h3)))

variable (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure B) [IsProbabilityMeasure ν] (ξ : Measure C) [IsProbabilityMeasure ξ]

theorem actual_measured_clauseTie_le (t : Option J) :
    (∫ p,a.clauseTie b c t p ∂μ.prod (ν.prod ξ)) ≤
      (∫ x,a.quotient t x ∂μ)*(∫ y,b.softAt t y ∂ν) := by
  let f := fun p : A × B × C => a.quotient t p.1*b.softAt t p.2.1
  have hfm : Measurable f := ((a.measQuotient t).comp measurable_fst).mul
    ((b.measWeight (.inr t)).comp (measurable_fst.comp measurable_snd))
  have hR (p : A × B × C) : f p ∈ Set.Icc 0 1 := ⟨
    mul_nonneg (a.quotient_range t p.1).1 (b.simple_range t p.2.1).1,
    (mul_le_of_le_one_left (b.simple_range t p.2.1).1 (a.quotient_range t p.1).2).trans
      (b.simple_range t p.2.1).2⟩
  calc
    _ ≤ ∫ p,f p ∂μ.prod (ν.prod ξ) :=
      integral_mono (NorthRoundState.integrable_unit_variable _ (a.measClauseTie b c t) (a.clauseTie_range b c t))
        (NorthRoundState.integrable_unit_variable _ hfm hR) (a.clauseTie_le b c t)
    _ = _ := by
      unfold f
      rw [integral_prod_mul (a.quotient t) (fun p : B × C => b.softAt t p.1)]
      congr 1
      rw [show (fun p : B × C => b.softAt t p.1) = fun p => b.softAt t p.1 * (fun _ : C => (1:ℝ)) p.2
        from funext (fun p => (mul_one _).symm),integral_prod_mul (b.softAt t) (fun _ : C => (1:ℝ))]
      simp

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] in
/-- This is the real continuous bare-field expectation of the finite
selected clock-pair tie, for every tested adoption time including none. -/
theorem actual_measured_clauseTie_identity (t : Option J) :
    (∫ p,Probe.avg (legalClockLaw (a.record p.1) (b.record p.2.1) (c.record p.2.2)
        (a.fieldTie_normalizer_pos b c p)) (fun z => if z.1 = .inr t ∧ z.2.1 = .inr t then 1 else 0)
        ∂μ.prod (ν.prod ξ)) =
      ∫ p,a.clauseTie b c t p ∂μ.prod (ν.prod ξ) := by
  apply integral_congr_ae
  exact Eventually.of_forall (fun p => legalClockLaw_both _ _ _ (a.fieldTie_normalizer_pos b c p) t)

end MeasuredClock
#print axioms MeasuredClock.actual_measured_clauseTie_le
#print axioms MeasuredClock.actual_measured_clauseTie_identity
end Response.SATModel.EnergyBridge
