module

public import FVGibbsSpec
@[expose] public section

/-!
# Evaluating plus-exterior measures

The law is a finite mixture on the full product spin space. This gives
the finite expectation formula even for an arbitrary real-valued test.
Distance-ordered truncations are continuous cylinder functions.
-/

namespace FVGibbs
open MeasureTheory Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

theorem spin_extend {L : ℕ} (z : ℤ) (x : SpinChain.Spin L) (i : ℤ) :
    spin (extend z x) i = SpinReweight.bit z i x := by
  unfold spin extend SpinReweight.bit SpinChain.sign
  split_ifs <;> simp_all

theorem word_extend {L : ℕ} (z : ℤ) (x : SpinChain.Spin L) (w : List ℤ) :
    word (extend z x) w = SpinReweight.word z x w := by
  have he : spin (extend z x) = fun i => SpinReweight.bit z i x := funext (spin_extend z x)
  rw [word, he]
  rfl

theorem integral_plus (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) (f : Config → ℝ) :
    (∫ s, f s ∂(plus β σ j n ω : Measure Config)) =
      ∑ x, mass β σ j n ω x * f (extend (left j n) x) := by
  change (∫ s, f s ∂Measure.sum fun x =>
    ENNReal.ofReal (mass β σ j n ω x) • Measure.dirac (extend (left j n) x)) = _
  rw [Measure.sum_fintype, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mass_nonneg β σ j n ω x),
      smul_eq_mul]
  · exact fun x _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem real_plus (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω)
    {A : Set Config} (hA : MeasurableSet A) :
    (plus β σ j n ω : Measure Config).real A =
      ∑ x, mass β σ j n ω x * A.indicator (fun _ => (1:ℝ)) (extend (left j n) x) := by
  rw [← integral_plus, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

theorem code_plus (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) (w : List ℤ) :
    code (plus β σ j n ω) w = FVChaos.mean β σ j w n ω := by
  rw [code, integral_plus]
  simp only [word_extend]
  rfl

theorem continuous_spin (i : ℤ) : Continuous (fun s => spin s i) :=
  (continuous_of_discreteTopology (f := fun a : Bool => if a then (1:ℝ) else -1)).comp
    (continuous_apply i)

theorem continuous_word (w : List ℤ) : Continuous (fun s => word s w) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih => exact (continuous_spin i).mul ih

theorem continuous_trunc (β σ : ℝ) (ω : Ω) (i : ℤ) (m : ℕ) :
    Continuous (trunc β σ ω i m) := by
  have hs := continuous_spin
  unfold trunc
  fun_prop

theorem isOpen_bad (β σ : ℝ) (ω : Ω) (i : ℤ) (r : ℕ) (ε : ℝ) :
    IsOpen (bad β σ ω i r ε) := by
  rw [bad, Set.ofPred_exists]
  refine isOpen_iUnion fun m => ?_
  by_cases h : r < m
  · simp only [h, true_and]
    exact isOpen_lt continuous_const
      (((continuous_trunc β σ ω i m).sub (continuous_trunc β σ ω i r)).abs)
  · simp [h]

theorem measurable_bad (β σ : ℝ) (ω : Ω) (i : ℤ) (r : ℕ) (ε : ℝ) :
    MeasurableSet (bad β σ ω i r ε) := (isOpen_bad β σ ω i r ε).measurableSet

theorem measurable_mass (β σ : ℝ) (j : Selection) (n : ℕ) (x : SpinChain.Spin (size n)) :
    Measurable (fun ω => mass β σ j n ω x) := by
  have h : Measurable (fun d : ChainBoundary.Draw (size n) => ChainBoundary.law β σ 1 d x) := by
    unfold ChainBoundary.law Covariance.law Covariance.norm Covariance.ray
      ChainBoundary.charge SpinChain.energy
    fun_prop
  exact h.comp (measurable_project _ _ _)

theorem bad_section (β σ : ℝ) (s : Config) (i : ℤ) (r : ℕ) (ε : ℝ) :
    MeasurableSet {ω : Ω | s ∈ bad β σ ω i r ε} := by
  change MeasurableSet {ω : Ω | ∃ m : ℕ, r < m ∧ ε < |trunc β σ ω i m s - trunc β σ ω i r s|}
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun m => ?_
  by_cases h : r < m
  · simp only [h, true_and]
    apply measurableSet_lt measurable_const
    unfold trunc coeff
    fun_prop
  · simp [h]

theorem measurable_risk (β σ : ℝ) (j : Selection) (n : ℕ) (i : ℤ) (r : ℕ) (ε : ℝ) :
    Measurable (fun ω => risk β σ j n ω i r ε) := by
  have h (s : Config) : Measurable (fun ω =>
      (bad β σ ω i r ε).indicator (fun _ => (1:ℝ)) s) := by
    have he (ω : Ω) : (bad β σ ω i r ε).indicator (fun _ => (1:ℝ)) s =
        {u : Ω | s ∈ bad β σ u i r ε}.indicator (fun _ => (1:ℝ)) ω := by
      simp only [Set.indicator, Set.mem_ofPred_eq]
    simp only [he]
    exact measurable_const.indicator (bad_section β σ s i r ε)
  have he (ω : Ω) := real_plus β σ j n ω (measurable_bad β σ ω i r ε)
  simp only [risk, he]
  exact Finset.measurable_fun_sum _ fun x _ =>
    (measurable_mass β σ j n x).mul (h (extend (left j n) x))

end
end FVGibbs
