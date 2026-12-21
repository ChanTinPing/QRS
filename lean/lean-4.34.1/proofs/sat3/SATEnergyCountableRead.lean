module

public import SATReverseCountablePosteriorPortTilt
@[expose] public section

/-! Countable Bayes normalization. Null or infinite total mass is sent
to the zero subprobability, rather than silently dividing a real by ∞. -/
noncomputable section
open scoped Classical ENNReal Topology NNReal
open Finset MeasureTheory
namespace Response.SATModel.ReverseReport

variable {W J : Type}
def binMass (r : W → J) (a : W → ℝ≥0∞) (j : J) : ℝ≥0∞ :=
  ∑' w, if r w = j then a w else 0

def readMass (r : W → J) (a : W → ℝ≥0∞) (j : J) : ℝ≥0∞ :=
  binMass r a j / (∑' w, a w)

theorem readMass_total (r : W → J) (a : W → ℝ≥0∞) (S : Finset J) :
    ∑ j ∈ S, readMass r a j ≤ 1 := by
  have h : ∑ j ∈ S, binMass r a j ≤ ∑' w, a w := by
    unfold binMass
    rw [← Summable.tsum_finsetSum (fun _ _ => (CompleteLattice.summable (α := ℝ≥0∞)))]
    refine (_root_.tsum_le_tsum (α := ENNReal)) fun w => ?_
    by_cases hw : r w ∈ S
    · rw [sum_eq_single (r w)]
      · simp
      · intro t _ ht
        exact ite_eq_right (Ne.symm ht)
      · exact fun hno => (hno hw).elim
    · apply le_trans (b := (0 : ℝ≥0∞)) _ bot_le
      apply le_of_eq; apply sum_eq_zero; intro j hj
      exact ite_eq_right (fun he : r w = j => hw (he.symm ▸ hj))
  simp only [readMass,div_eq_mul_inv,← sum_mul]
  exact (ENNReal.div_le_div_right h _).trans ENNReal.div_self_le_one

theorem readMass_le (r : W → J) (a : W → ℝ≥0∞) (j : J) : readMass r a j ≤ 1 := by
  simpa only [sum_singleton] using readMass_total r a {j}

def countableRead (r : W → J) (a : W → ℝ≥0∞) : CompactPosterior J :=
  ⟨fun j => ⟨(readMass r a j).toReal,ENNReal.toReal_nonneg,
    (ENNReal.toReal_mono ENNReal.one_ne_top (readMass_le r a j)).trans_eq ENNReal.toReal_one⟩,
    fun S => by
      have hn (j : J) : readMass r a j ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (readMass_le r a j)
      change ∑ j ∈ S,(readMass r a j).toReal ≤ 1
      rw [← ENNReal.toReal_sum (fun j _ => hn j)]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top (readMass_total r a S)).trans_eq ENNReal.toReal_one⟩

theorem countableRead_read (r : W → J) (a : W → ℝ≥0∞) (j : J) :
    (compactPosteriorCoeff j (countableRead r a) : ℝ≥0∞) = readMass r a j := by
  change ENNReal.ofReal (readMass r a j).toReal = _
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (readMass_le r a j))

theorem measurable_countableRead [Countable W] [Countable J] {X : Type} [MeasurableSpace X]
    (r : W → J) (a : X → W → ℝ≥0∞) (h : ∀ w, Measurable (fun x => a x w)) :
    Measurable (fun x => countableRead r (a x)) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro j
  apply Measurable.subtype_mk
  apply Measurable.ennreal_toReal
  apply Measurable.div _ (Measurable.tsum h)
  apply Measurable.tsum
  intro w
  by_cases hw : r w = j
  · simpa only [hw,ite_true] using h w
  · simp only [hw,ite_false]
    exact measurable_const

#print axioms measurable_countableRead
end Response.SATModel.ReverseReport
