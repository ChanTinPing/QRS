module

public import TrueFourCycleIndependentOffNativeLowerTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Topology Classical
noncomputable section

theorem independent_off_bit_sum_bad_conjunction {X : Type*}
    (D : OutcomeLaw X) (A B C : X→Prop) :
    prob D (fun w=>decide (¬(A w∧B w∧C w))) ≤
      prob D (fun w=>decide (¬A w))+
      prob D (fun w=>decide (¬B w))+
      prob D (fun w=>decide (¬C w)) := by
  have eq : (fun w=>decide (¬(A w∧B w∧C w))) =
      (fun w=>(decide (¬A w) || decide (¬B w)) || decide (¬C w)) := by
    funext w
    by_cases ha : A w <;> by_cases hb : B w <;> by_cases hc : C w <;> simp [ha,hb,hc]
  rw [eq]
  exact (finite_prob_or_bound D _ _).trans
    (add_le_add_left (finite_prob_or_bound D _ _) _)

def independentOffPrefixLaw (n : ℕ) :=
  prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)

def independentOffHost (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) : Graph :=
  host (physicalCompleteGraph n) w

/-- Use the existing literal original-rank direct debt and strict
capacity. The three supplied probabilities are exactly the genuinely
remaining forecast inputs, with no extra joint coupling assumption. -/
theorem independent_off_native_lower_tail_from_separate_forecasts
    (Q : ∀ n, PrefixTrace (lowerCommonSteps n)→Fin n→Fin n→ℝ)
    (p : ℕ→ℝ)
    (hNom : ∀ δ>0, Tendsto (fun n=>prob (independentOffPrefixLaw n)
      (fun w=>decide (independentOffNominalScore (Q n w) (p n)< -(δ*(n:ℝ)^(3/2:ℝ)))))
      atTop (𝓝 0))
    (hCenter : ∀ δ>0, Tendsto (fun n=>prob (independentOffPrefixLaw n)
      (fun w=>decide (independentOffNominalScore (Q n w)
        (nativePrefixMeanDensity n (independentOffHost n w)) <
        independentOffNominalScore (Q n w) (p n)-δ*(n:ℝ)^(3/2:ℝ))))
      atTop (𝓝 0))
    (hActual : ∀ δ>0, Tendsto (fun n=>prob (independentOffPrefixLaw n)
      (fun w=>decide (
        independentOffNominalScore (nativePrefixTrueMarginal n (independentOffHost n w))
          (nativePrefixMeanDensity n (independentOffHost n w)) <
        independentOffNominalScore (Q n w) (nativePrefixMeanDensity n (independentOffHost n w))-
          δ*(n:ℝ)^(3/2:ℝ))))
      atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (prefixC4OffLowerTail prefixIndependentOffRatio (-ε)) atTop (𝓝 0) := by
  apply independent_off_native_lower_tail_of_forecast Q p _ ε hε
  intro δ hδ
  have h := ((hNom δ hδ).add (hCenter δ hδ)).add (hActual δ hδ)
  simp only [add_zero] at h
  apply squeeze_zero' _ _ h
  · exact Filter.Eventually.of_forall (fun n=>by
      unfold prob
      apply Finset.sum_nonneg
      intro w hw
      apply mul_nonneg ((independentOffPrefixLaw n).weight_nonneg w hw)
      unfold bit
      split <;> norm_num)
  · apply Filter.Eventually.of_forall
    intro n
    let A (w : PrefixTrace (lowerCommonSteps n)) :=
      -(δ*(n:ℝ)^(3/2:ℝ)) ≤ independentOffNominalScore (Q n w) (p n)
    let B (w : PrefixTrace (lowerCommonSteps n)) :=
      independentOffNominalScore (Q n w) (p n) - δ*(n:ℝ)^(3/2:ℝ) ≤
        independentOffNominalScore (Q n w) (nativePrefixMeanDensity n (independentOffHost n w))
    let C (w : PrefixTrace (lowerCommonSteps n)) :=
      independentOffNominalScore (Q n w) (nativePrefixMeanDensity n (independentOffHost n w)) -
          δ*(n:ℝ)^(3/2:ℝ) ≤ independentOffNominalScore
            (nativePrefixTrueMarginal n (independentOffHost n w))
            (nativePrefixMeanDensity n (independentOffHost n w))
    have hEvents : (fun w => decide (¬independentOffForecastGood n w (Q n w) (p n) (δ*(n:ℝ)^(3/2:ℝ)))) =
        (fun w => decide (¬(A w ∧ B w ∧ C w))) := by
      funext w
      exact Bool.decide_congr Iff.rfl
    rw [hEvents]
    simpa only [A, B, C, not_le, independentOffPrefixLaw] using
      independent_off_bit_sum_bad_conjunction (independentOffPrefixLaw n) A B C

end
end JSP960.TrueFourCycle
