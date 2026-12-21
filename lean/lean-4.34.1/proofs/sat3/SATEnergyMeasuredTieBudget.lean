module

public import SATEnergyMeasuredClockTie
@[expose] public section

/-!
# North's finite and infinite clock tie budget under the true clause law

The finite time tie bill sums across all rounds with one vacancy
budget, rather than paying once per round. The infinite-time tie
charges the independently labelled failure to adopt.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open MeasureTheory Filter Finset Response.ER
namespace MeasuredClock
variable {J : Type} [Fintype J]
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (a : MeasuredClock A J) (b : MeasuredClock B J) (c : MeasuredClock C J)
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν]
    (ξ : Measure C) [IsProbabilityMeasure ξ]

theorem sum_quotient_some_le :
    (∑ t : J,(∫ x,a.quotient (some t) x ∂μ)) ≤ 1 := by
  rw [← integral_finsetSum _ (fun t _ => NorthRoundState.integrable_unit_variable _
    (a.measQuotient (some t)) (a.quotient_range (some t)))]
  have hb (s : A) : (∑ t : J,a.quotient (some t) s) ∈ Set.Icc 0 1 := by
    refine ⟨sum_nonneg (fun t _ => (a.quotient_range (some t) s).1),?_⟩
    unfold quotient softAt
    rw [← sum_div]
    apply (div_le_one (sub_pos.mpr (a.belowOne s))).mpr
    have hh := branchSoft_le (a.record s)
    unfold branchSoft at hh
    rw [Fintype.sum_option] at hh
    linarith [(a.record s).nonneg (.inr none)]
  have hi := NorthRoundState.integrable_unit_variable μ
    (Finset.measurable_sum _ (fun t _ => a.measQuotient (some t))) hb
  exact (integral_mono hi (integrable_const 1) (fun s => (hb s).2)).trans_eq (by simp)

theorem quotient_none_le {tail : ℝ} (ht : 0 ≤ tail)
    (h : ∀ s,a.softAt none s ≤ tail*branchSoft (a.record s)) :
    (∫ x,a.quotient none x ∂μ) ≤ tail := by
  refine (integral_mono (NorthRoundState.integrable_unit_variable μ (a.measQuotient none) (a.quotient_range none))
    (integrable_const tail) (fun s => ?_)).trans_eq (by simp)
  exact (div_le_iff₀ (sub_pos.mpr (a.belowOne s))).mpr
    ((h s).trans (mul_le_mul_of_nonneg_left (branchSoft_le (a.record s)) ht))

theorem measured_sum_clauseTie_le {ε tail : ℝ} (he : 0 ≤ ε) (ht : 0 ≤ tail)
    (hFinite : ∀ t : J,(∫ y,b.softAt (some t) y ∂ν) ≤ ε)
    (hTail : ∀ s,a.softAt none s ≤ tail*branchSoft (a.record s)) :
    (∑ t : Option J,∫ p,a.clauseTie b c t p ∂μ.prod (ν.prod ξ)) ≤ ε+tail := by
  have hV : (∫ y,b.softAt none y ∂ν) ≤ 1 :=
    (integral_mono (NorthRoundState.integrable_unit_variable ν (b.measWeight (.inr none)) (b.simple_range none))
      (integrable_const 1) (fun y => (b.simple_range none y).2)).trans_eq (by simp)
  have hU (t : Option J) : 0 ≤ ∫ x,a.quotient t x ∂μ := integral_nonneg (fun x => (a.quotient_range t x).1)
  rw [Fintype.sum_option]
  calc
    _ ≤ (∫ x,a.quotient none x ∂μ)*(∫ y,b.softAt none y ∂ν)+
       ∑ t : J,(∫ x,a.quotient (some t) x ∂μ)*(∫ y,b.softAt (some t) y ∂ν) :=
      add_le_add (a.actual_measured_clauseTie_le b c μ ν ξ none)
        (sum_le_sum (fun t _ => a.actual_measured_clauseTie_le b c μ ν ξ (some t)))
    _ ≤ tail+ε := by
      apply add_le_add ((mul_le_of_le_one_right (hU _) hV).trans (a.quotient_none_le μ ht hTail))
      calc
        _ ≤ ∑ t : J,ε*(∫ x,a.quotient (some t) x ∂μ) := sum_le_sum (fun t _ => by
          rw [mul_comm ε]
          exact mul_le_mul_of_nonneg_left (hFinite t) (hU _))
        _ ≤ ε := by
          rw [← mul_sum]
          exact mul_le_of_le_one_right he (a.sum_quotient_some_le μ)
    _ = _ := add_comm _ _

theorem true_clause_soft_pair_tie {ε tail : ℝ} (he : 0 ≤ ε) (ht : 0 ≤ tail)
    (hFinite : ∀ t : J,(∫ y,b.softAt (some t) y ∂ν) ≤ ε)
    (hTail : ∀ s,a.softAt none s ≤ tail*branchSoft (a.record s)) :
    (∫ p,Probe.avg
        (legalClockLaw (a.record p.1) (b.record p.2.1) (c.record p.2.2)
          (a.fieldTie_normalizer_pos b c p))
        (fun z => if ∃ t : Option J, z.1 = .inr t ∧ z.2.1 = .inr t then 1 else 0)
        ∂μ.prod (ν.prod ξ)) ≤ ε+tail := by
  let Φ (t : Option J) (z : ClockStatus J × ClockStatus J × ClockStatus J) : ℝ :=
    if z.1 = .inr t ∧ z.2.1 = .inr t then 1 else 0
  have ht' (z : ClockStatus J × ClockStatus J × ClockStatus J) :
      (if ∃ t : Option J, z.1 = .inr t ∧ z.2.1 = .inr t then 1 else 0 : ℝ) = ∑ t : Option J,Φ t z := by
    by_cases h : ∃ t : Option J, z.1 = .inr t ∧ z.2.1 = .inr t
    · obtain ⟨t,h₁,h₂⟩ := h
      simp [Φ,h₁,h₂]
    · simp only [h,ite_false]
      symm
      exact sum_eq_zero (fun t _ => ite_eq_right (fun ht' => h ⟨t,ht'⟩))
  let Q (p : A × B × C) :=
    legalClockLaw (a.record p.1) (b.record p.2.1) (c.record p.2.2) (a.fieldTie_normalizer_pos b c p)
  have hEq (p : A × B × C) :
      Probe.avg (Q p) (fun z => if ∃ t : Option J, z.1 = .inr t ∧ z.2.1 = .inr t then 1 else 0) =
        ∑ t : Option J,a.clauseTie b c t p := by
    simp_rw [ht',Probe.avg_sum]
    apply sum_congr rfl
    intro t _
    exact legalClockLaw_both _ _ _ (a.fieldTie_normalizer_pos b c p) t
  change (∫ p,Probe.avg (Q p) (fun z => if ∃ t : Option J, z.1 = .inr t ∧ z.2.1 = .inr t
    then 1 else 0) ∂μ.prod (ν.prod ξ)) ≤ ε+tail
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun t _ => NorthRoundState.integrable_unit_variable _
    (a.measClauseTie b c t) (a.clauseTie_range b c t))]
  exact a.measured_sum_clauseTie_le b c μ ν ξ he ht hFinite hTail

end MeasuredClock
#print axioms MeasuredClock.measured_sum_clauseTie_le
#print axioms MeasuredClock.true_clause_soft_pair_tie
end Response.SATModel.EnergyBridge
