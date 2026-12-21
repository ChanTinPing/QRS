module

public import SATReverseMeasurableEventKL
@[expose] public section

/-! End of XXV §4: forgetting a concealed coordinate means re-drawing it
conditional on the retained coordinates without changing the answer.  Once
that operation is an actual common Markov kernel, and the comparison law is
invariant under it, the *original* entropy budget also pays for the observable
difference from the original law's own forgotten version. -/
noncomputable section
open scoped ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory
namespace Response.SATModel.ReverseReport

theorem forgotten_report_event_kl {A : Type*} [MeasurableSpace A]
    (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (erase : Kernel A A) [IsMarkovKernel erase]
    (hFixed : erase ∘ₘ Q = Q) (hFinite : klDiv P Q ≠ ∞) (s : Set A) :
    |P.real s - (erase ∘ₘ P).real s|^2 ≤ 16 * (klDiv P Q).toReal := by
  have hContract := klDiv_comp_right_le P Q erase
  have hCompFinite : klDiv (erase ∘ₘ P) (erase ∘ₘ Q) ≠ ∞ := ne_top_of_le_ne_top hFinite hContract
  have hCompReal := ENNReal.toReal_mono hFinite hContract
  have hFirst := measurable_event_kl P Q (s:=s) hFinite
  have hAgain := measurable_event_kl (erase ∘ₘ P) (erase ∘ₘ Q) (s:=s) hCompFinite
  rw [hFixed] at hAgain hCompReal
  have hSecond : |Q.real s - (erase ∘ₘ P).real s|^2 ≤ 4 * (klDiv P Q).toReal := by
    rw [abs_sub_comm]
    exact hAgain.trans (mul_le_mul_of_nonneg_left hCompReal (by norm_num))
  have hTriangle : |P.real s - (erase ∘ₘ P).real s| ≤
      |P.real s - Q.real s| + |Q.real s - (erase ∘ₘ P).real s| :=
    abs_sub_le _ _ _
  have hSquare := pow_le_pow_left₀ (abs_nonneg _) hTriangle 2
  nlinarith only [hSquare,hFirst,hSecond,
    sq_nonneg (|P.real s - Q.real s| - |Q.real s - (erase ∘ₘ P).real s|)]

#print axioms forgotten_report_event_kl
end Response.SATModel.ReverseReport

