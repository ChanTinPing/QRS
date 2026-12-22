module

public import TrueFourCycleRestoreProbeThresholds
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open scoped BigOperators Classical
noncomputable section

abbrev RestorePorts := Fin 4⊕Unit

def restoreRimSlotCut (J : Finset (Fin 4)) (u : ℝ) (i : RestorePorts) : Option ℝ :=
  match i with
  | .inl i=>if i∈J then some u else none
  | .inr _=>none

theorem restore_rim_bits_lifted_as_probe (J : Finset (Fin 4)) (x : RestorePorts→ℝ) :
    (∏ i∈J,restoreRealBit (1<x (.inl i))) =
      restoreRealBit (restoreReadCuts (restoreRimSlotCut J 1) x) := by
  rw [restore_product_bits_is_threshold]
  congr 1
  apply propext
  constructor
  · intro h i
    cases i with
    | inl i => exact h i
    | inr _ => trivial
  · intro h i
    exact h (.inl i)

def restoreGateProbe (K : Finset (Fin 4)) (u : ℝ) (i : RestorePorts) : Option ℝ :=
  match i with
  | .inl i=>if i∈K then some u else none
  | .inr _=>some u

def restoreBoostedProbe (J : Finset (Fin 4)) (gate : RestorePorts→Option ℝ) (i : RestorePorts) : Option ℝ :=
  restoreJoinCut (restoreRimSlotCut J 1 i) (gate i)

def restorePhysicalProbeDelta (K : Finset (Fin 4)) (q : ℝ)
    (gate : RestorePorts→Option ℝ) (x : RestorePorts→ℝ) : ℝ :=
  let R := fun i : Fin 4=>restoreRealBit (1<x (.inl i))
  restoreRealBit (restoreReadCuts gate x)*
    ((∏ i,(restoreKillMask K R i-q))-(∏ i,(R i-q)))

/-- Finite signed sum; each probe combines its terminal and gate
    thresholds on the same five physical lifetime resources. -/
theorem restore_probe_delta_signed_fold (K : Finset (Fin 4)) (q : ℝ)
    (gate : RestorePorts→Option ℝ) (x : RestorePorts→ℝ) :
    restorePhysicalProbeDelta K q gate x =
      -∑ J : Finset (Fin 4),
        if (J∩K).Nonempty then (-q)^Jᶜ.card*
          restoreRealBit (restoreReadCuts (restoreBoostedProbe J gate) x) else 0 := by
  unfold restorePhysicalProbeDelta
  dsimp only
  rw [restore_centered_killed_monomials,mul_neg,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun J _=>?_
  by_cases hJ : (J∩K).Nonempty
  · simp only [ite_eq_left hJ,restore_rim_bits_lifted_as_probe]
    rw [mul_left_comm,mul_comm (restoreRealBit (restoreReadCuts gate x)),
      restore_mul_probes_one_event]
    rfl
  · simp only [ite_eq_right hJ,mul_zero]

/-- All three sectors of a singly-diagonalled rim stay signed through
    the per-mark law. This is before a true occupied roster is summed. -/
theorem restore_both_winner_split (c a b d e : ℝ) (L R earlier : Bool) :
    restoreRimTwoIncrement c a b d e L R earlier =
      restoreRimLeftIncrement c a b d e L + restoreRimRightIncrement c a b d e R -
        (if L && R then
          if earlier then restoreRimRightIncrement c a b d e true
          else restoreRimLeftIncrement c a b d e true
        else 0) := by
  have h := restore_rim_interaction_exact c a b d e L R earlier
  unfold restoreRimInteraction at h
  cases L <;> cases R <;> cases earlier <;> simp_all <;> linarith

theorem restore_probe_delta_integral (ν : RestorePorts→Measure ℝ)
    [∀ i,IsProbabilityMeasure (ν i)] (K : Finset (Fin 4)) (q : ℝ)
    (gate : RestorePorts→Option ℝ) :
    (∫ x,restorePhysicalProbeDelta K q gate x ∂(Measure.pi ν)) =
      -∑ J : Finset (Fin 4),if (J∩K).Nonempty then
        (-q)^Jᶜ.card*(∏ i,restoreCutLaw (ν i) (restoreBoostedProbe J gate i)) else 0 := by
  have hMeas (r : RestorePorts→Option ℝ) : Measurable (fun x=>restoreRealBit (restoreReadCuts r x)) := by
    have hSet : MeasurableSet {x : RestorePorts→ℝ | restoreReadCuts r x} := by
      unfold restoreReadCuts
      simp only [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro i
      cases hi : r i
      · simp [restoreReadCut]
      · simp only [restoreReadCut]
        exact measurableSet_lt measurable_const (measurable_pi_apply i)
    exact measurable_const.indicator hSet
  simp_rw [restore_probe_delta_signed_fold]
  rw [integral_neg,integral_finsetSum]
  · congr 1
    refine sum_congr rfl fun J _=>?_
    by_cases h : (J∩K).Nonempty
    · simp only [ite_eq_left h,integral_const_mul,restore_read_cuts_integral]
    · simp [h]
  · intro J _
    by_cases h : (J∩K).Nonempty
    · simp only [ite_eq_left h]
      have hI : Integrable (fun x=>restoreRealBit (restoreReadCuts (restoreBoostedProbe J gate) x)) (Measure.pi ν) := by
        apply (integrable_const (1:ℝ)).mono' (hMeas _).aestronglyMeasurable
        exact Filter.Eventually.of_forall fun x=>by unfold restoreRealBit; split <;> simp
      exact hI.const_mul _
    · simp [h]

end
end JSP960.TrueFourCycle
