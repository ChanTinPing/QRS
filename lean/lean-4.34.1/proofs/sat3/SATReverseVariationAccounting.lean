module

public import SATReverseTensorTV
public import SATReverseMixingKL
@[expose] public section

/-! Eventwise pricing of two responses using the same countable
marked-word draw. A degree cutoff will be applied only after capping
the readout at TV one. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
namespace Response.SATModel.ReverseReport

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem tv_rev (P Q : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    jointEventTV P Q ≤ jointEventTV Q P := by
  apply csSup_le (eventValues_nonempty ..)
  rintro _ ⟨U,hU,rfl⟩
  rw [← neg_sub]
  exact (neg_le_abs _).trans (abs_event_le_jointEventTV Q P hU)

theorem tv_event_price (P Q : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (b : ℝ≥0∞) (h : ∀ U,MeasurableSet U → P U ≤ Q U+b) :
    ENNReal.ofReal (jointEventTV P Q) ≤ b := by
  by_cases ht : b=∞
  · simp [ht]
  rw [ENNReal.ofReal_le_iff_le_toReal ht]
  apply csSup_le (eventValues_nonempty ..)
  rintro _ ⟨U,hU,rfl⟩
  have hp := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top Q U,ht⟩) (h U hU)
  rw [ENNReal.toReal_add (measure_ne_top Q U) ht] at hp
  unfold Measure.real
  linarith only [hp]

theorem tv_mix [Countable A] [MeasurableSingletonClass A]
    (P : Measure A) [IsProbabilityMeasure P]
    (K L : A → Measure B) [∀ a,IsProbabilityMeasure (K a)] [∀ a,IsProbabilityMeasure (L a)] :
    ENNReal.ofReal (jointEventTV (fromCountable K ∘ₘ P) (fromCountable L ∘ₘ P)) ≤
      ∫⁻ a,ENNReal.ofReal (jointEventTV (K a) (L a)) ∂P := by
  refine tv_event_price _ _ _ fun U hU=>?_
  rw [Measure.bind_apply hU (fromCountable K).aemeasurable,
    Measure.bind_apply hU (fromCountable L).aemeasurable,
    ← lintegral_add_left (measurable_of_countable _)]
  exact lintegral_mono fun a=>event_tv_enn (K a) (L a) hU

#print axioms tv_mix
end Response.SATModel.ReverseReport
