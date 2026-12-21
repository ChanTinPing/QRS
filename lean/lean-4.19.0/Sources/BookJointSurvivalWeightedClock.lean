module

public import BookJointSurvivalRawClock
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Measure.WithDensity
@[expose] public section

/-! Weighted private-order chamber weights. -/

namespace JSP960.BookJointSurvival
open MeasureTheory Set JSP960.PriorityClockLaw
open scoped BigOperators ENNReal

/-- Product of identical finite measures; the weight of one full ordering
is the total product mass divided by the factorial. Equivalently, take the
base clock measure with any common integrable density as the finite measure.
This is a numerical chamber integral, not off-core independence. -/
theorem weighted_ordered_simplex (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν]
    (hPos : ν Set.univ ≠ 0) (m : ℕ) :
    (Measure.pi (fun _ : Fin m => ν)) {x : Fin m → ℝ | StrictMono x} =
      (ν Set.univ)^m * (m.factorial : ℝ≥0∞)⁻¹ := by
  classical
  let a := ν Set.univ
  let μ : Measure ℝ := a⁻¹ • ν
  have ha : a ≠ ⊤ := measure_ne_top _ _
  let : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hPos ha⟩
  let : NullSingletonClass μ := ⟨by
    intro x
    dsimp only [μ]
    rw [smul_apply,measure_singleton,smul_zero]⟩
  have hScale : a • μ = ν := by
    dsimp only [μ]
    rw [smul_smul,ENNReal.mul_inv_cancel hPos ha,one_smul]
  have hPi : (Measure.pi (fun _ : Fin m => ν)) = a^m • clockMeasure μ := by
    apply Measure.pi_eq
    intro s _
    rw [smul_apply,smul_eq_mul,clockMeasure,Measure.pi_pi]
    conv_rhs => arg 2; ext i; rw [← hScale,smul_apply,smul_eq_mul]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [hPi,smul_apply,smul_eq_mul]
  have h := uniform_rank μ (Equiv.refl (Fin m))
  simpa [chamber] using congrArg (fun x : ℝ≥0∞ => a^m*x) h

/-- The same weighted simplex for a common measurable density, in terms
of the one-step integral, not a normalized conditional law. -/
theorem density_ordered_simplex (μ : Measure ℝ) [NullSingletonClass μ] (f : ℝ → ℝ≥0∞)
    (hPos : (∫⁻ t, f t ∂μ) ≠ 0) (hFin : (∫⁻ t, f t ∂μ) < ⊤) (m : ℕ) :
    (Measure.pi (fun _ : Fin m => μ.withDensity f)) {x : Fin m → ℝ | StrictMono x} =
      (∫⁻ t, f t ∂μ)^m * (m.factorial : ℝ≥0∞)⁻¹ := by
  let ν := μ.withDensity f
  have hMass : ν Set.univ = ∫⁻ t, f t ∂μ := by
    simp [ν,withDensity_apply _ MeasurableSet.univ]
  let : IsFiniteMeasure ν := ⟨by rwa [hMass]⟩
  let : NullSingletonClass ν := ⟨fun x =>
    withDensity_absolutelyContinuous μ f (measure_singleton x)⟩
  rw [← hMass]
  exact weighted_ordered_simplex ν (by rwa [hMass]) m


/-- The multinomial factor that merges the ordered simplex estimates
of independent retained chains. It is bounded by the number of words
over the chain labels, with no extra factorial loss. -/
theorem factorial_sum_le_chains_pow_prod {ι : Type*} (S : Finset ι) (m : ι → ℕ) :
    (∑ i ∈ S, m i).factorial ≤
      S.card^(∑ i ∈ S, m i) * ∏ i ∈ S, (m i).factorial := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    let A := m i
    let B := ∑ j ∈ S, m j
    let C := S.card
    let P := ∏ j ∈ S, (m j).factorial
    change (A+B).factorial ≤ (C+1)^(A+B)*(A.factorial*P)
    have hChoose : (A+B).choose B * B.factorial * A.factorial = (A+B).factorial := by
      simpa only [Nat.add_sub_cancel_right] using
        Nat.choose_mul_factorial_mul_factorial (show B ≤ A+B by omega)
    have hBin : C^B * (A+B).choose B ≤ (C+1)^(A+B) := by
      rw [add_pow]
      have hh := Finset.single_le_sum
        (f := fun j => C^j * 1^((A+B)-j) * (A+B).choose j)
        (fun j _ => Nat.zero_le _) (a := B)
        (Finset.mem_range.mpr (show B < A+B+1 by omega))
      simpa only [one_pow,mul_one,Nat.cast_id] using hh
    calc
      _ = ((A+B).choose B * B.factorial) * A.factorial := hChoose.symm
      _ ≤ ((A+B).choose B * (C^B*P)) * A.factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      _ = (C^B * (A+B).choose B)*(A.factorial*P) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hBin

/-- Useful real version when integrating the per-step survival envelope,
so that a Poisson/exponential series can sum over total ordinary births. -/
theorem product_chain_volumes_le {ι : Type*} (S : Finset ι) (m : ι → ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    (∏ i ∈ S, a^(m i) / ((m i).factorial : ℝ)) ≤
      ((S.card : ℝ)*a)^(∑ i ∈ S,m i) / (((∑ i ∈ S,m i : ℕ)).factorial : ℝ) := by
  rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,mul_pow]
  have hD : 0 < (∏ i ∈ S, ((m i).factorial : ℝ)) :=
    Finset.prod_pos fun i _ => by
      exact_mod_cast Nat.factorial_pos (m i)
  have hN : 0 < (((∑ i ∈ S, m i : ℕ)).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (∑ i ∈ S, m i)
  apply (div_le_div_iff₀ hD hN).2
  have hCross : (((∑ i ∈ S, m i : ℕ)).factorial : ℝ) ≤
      (S.card : ℝ)^(∑ i ∈ S,m i) * ∏ i ∈ S, ((m i).factorial : ℝ) := by
    exact_mod_cast factorial_sum_le_chains_pow_prod S m
  calc
    _ ≤ a^(∑ i ∈ S,m i) * ((S.card : ℝ)^(∑ i ∈ S,m i) *
        ∏ i ∈ S, ((m i).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hCross (pow_nonneg ha _)
    _ = _ := by ring


end JSP960.BookJointSurvival

