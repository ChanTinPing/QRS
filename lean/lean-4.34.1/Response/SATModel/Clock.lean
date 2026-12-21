module

public import Response.SATModel.Model
public import Mathlib.Probability.Distributions.Poisson.Basic
@[expose] public section

/-!
The count error is exactly the one-dimensional clock error. No regularity
of the optimization problem, or uniformity over its maximizers, is assumed.
-/

noncomputable section
open Finset Real Filter
open scoped BigOperators Topology
namespace Response.SATModel

variable {n m : ℕ}

/-- Insert a clause in slot zero. -/
def insertClause (c : Clause n) (F : Formula n m) : Formula n (m+1) :=
  Fin.cons (α := fun _ => Clause n) c F

theorem expect_cons {X : Type} [Fintype X] (f : (Fin (m+1) → X) → ℝ) :
    (𝔼 F, f F) = 𝔼 x : X, 𝔼 G : Fin m → X, f (Fin.cons (α := fun _ => X) x G) := by
  let e : X × (Fin m → X) ≃ (Fin (m+1) → X) := Fin.consEquiv (fun _ => X)
  rw [← Fintype.expect_equiv e (fun z => f (e z)) f (fun _ => rfl),
    ← Finset.univ_product_univ, Finset.expect_product]
  rfl

theorem violations_insert (c : Clause n) (F : Formula n m) (σ : Assignment n) :
    violations (insertClause c F) σ =
      (if ∀ j, σ (c j).1 ≠ (c j).2 then 1 else 0) + violations F σ := by
  rw [violations, card_filter, Fin.sum_univ_succ, violations, card_filter]
  simp only [insertClause, Fin.cons_zero, Fin.cons_succ]

theorem opt_insert (c : Clause n) (F : Formula n m) :
    opt F ≤ opt (insertClause c F) ∧ opt (insertClause c F) ≤ opt F + 1 := by
  constructor
  · obtain ⟨σ,h⟩ := exists_opt (insertClause c F)
    rw [h, violations_insert]
    exact (opt_le F σ).trans (Nat.le_add_left _ _)
  · obtain ⟨σ,h⟩ := exists_opt F
    rw [h]
    refine (opt_le _ σ).trans ?_
    rw [violations_insert]
    split <;> omega

theorem fixedMean_step (hn : 0 < n) (m : ℕ) :
    fixedMean n m ≤ fixedMean n (m + 1) ∧
    fixedMean n (m + 1) ≤ fixedMean n m + 1 := by
  let : NeZero n := ⟨hn.ne'⟩
  unfold fixedMean
  rw [expect_cons]
  constructor
  · exact le_expect univ_nonempty fun c _ =>
      expect_le_expect fun F _ => Nat.cast_le.mpr (opt_insert c F).1
  · apply expect_le univ_nonempty
    intro c _
    rw [← Fintype.expect_const (ι := Formula n m) (1:ℝ), ← expect_add_distrib]
    exact expect_le_expect fun F _ => by exact_mod_cast (opt_insert c F).2

theorem fixedMean_order (hn : 0 < n) {k m : ℕ} (h : k ≤ m) :
    fixedMean n k ≤ fixedMean n m ∧ fixedMean n m - fixedMean n k ≤ (m:ℝ) - k := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨le_rfl, by simp⟩
  | succ m _ ih =>
    obtain ⟨ha,hb⟩ := fixedMean_step hn m
    exact ⟨ih.1.trans ha, by rw [Nat.cast_succ]; linarith [ih.2]⟩

theorem fixedMean_lipschitz (hn : 0 < n) (m k : ℕ) :
    |fixedMean n m - fixedMean n k| ≤ |(m:ℝ) - k| := by
  rcases le_total k m with h|h
  · obtain ⟨ha,hb⟩ := fixedMean_order hn h
    exact (abs_of_nonneg (sub_nonneg.mpr ha)).trans_le (hb.trans (le_abs_self _))
  · rw [abs_sub_comm, abs_sub_comm (m:ℝ)]
    obtain ⟨ha,hb⟩ := fixedMean_order hn h
    exact (abs_of_nonneg (sub_nonneg.mpr ha)).trans_le (hb.trans (le_abs_self _))

variable {d : ℝ}

theorem poisson_nonneg (hd : 0 ≤ d) (k : ℕ) : 0 ≤ poissonWeight d k := by
  unfold poissonWeight
  positivity

theorem poisson_total (hd : 0 ≤ d) : HasSum (poissonWeight d) 1 :=
  ProbabilityTheory.hasSum_one_poissonMeasure ⟨d,hd⟩

theorem poisson_succ (d : ℝ) (k : ℕ) :
    poissonWeight d (k+1) * (↑(k+1:ℕ) : ℝ) = d * poissonWeight d k := by
  have h : (k:ℝ)+1 ≠ 0 := by positivity
  unfold poissonWeight
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

theorem poisson_first (hd : 0 ≤ d) :
    HasSum (fun k => poissonWeight d k * (k:ℝ)) d := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [poisson_succ, sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  simpa using (poisson_total hd).mul_left d

theorem poisson_second (hd : 0 ≤ d) :
    HasSum (fun k => poissonWeight d k * (k:ℝ)^2) (d*(d+1)) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
  refine (((poisson_first hd).add (poisson_total hd)).mul_left d).congr_fun ?_
  intro k
  rw [sq, ← mul_assoc, poisson_succ, Nat.cast_succ]
  ring

theorem poisson_clock (hd : 0 ≤ d) (m : ℕ) :
    HasSum (fun k => poissonWeight d k * ((k:ℝ) - m)^2) (d + (d - m)^2) := by
  have h := ((poisson_second hd).sub ((poisson_first hd).mul_left ((2:ℝ)*m))).add
    ((poisson_total hd).mul_left (m^2:ℝ))
  convert h using 1
  · funext k; ring
  · ring

theorem weighted_opt_summable (hn : 0 < n) (hd : 0 ≤ d) :
    Summable (fun k => poissonWeight d k * fixedMean n k) :=
  .of_nonneg_of_le (fun i => mul_nonneg (poisson_nonneg hd i) (fixedMean_nonneg _ _))
    (fun i => mul_le_mul_of_nonneg_left (fixedMean_le hn i) (poisson_nonneg hd i))
    (poisson_first hd).summable

theorem clock_sq (hn : 0 < n) (hd : 0 ≤ d) (m : ℕ) :
    ((∑' k, poissonWeight d k * fixedMean n k) - fixedMean n m)^2 ≤ d + (d - m)^2 := by
  let a := (∑' k, poissonWeight d k * fixedMean n k) - fixedMean n m
  have hw : HasSum (fun k => poissonWeight d k * fixedMean n k -
      poissonWeight d k * fixedMean n m) a := by
    simpa only [one_mul] using ((weighted_opt_summable hn hd).hasSum.sub
      ((poisson_total hd).mul_right (fixedMean n m)))
  have h := ((poisson_clock hd m).sub (hw.mul_left (2*a))).add ((poisson_total hd).mul_left (a^2))
  have hp := h.nonneg (by
    intro k
    have ht := fixedMean_lipschitz hn k m
    have ht' : (fixedMean n k - fixedMean n m)^2 ≤ ((k:ℝ) - m)^2 :=
      sq_le_sq.mpr ht
    calc
      _ = poissonWeight d k *
        (((k:ℝ)-m)^2 - (fixedMean n k - fixedMean n m)^2 +
        (fixedMean n k - fixedMean n m - a)^2) := by ring
      _ ≥ 0 := mul_nonneg (poisson_nonneg hd k) (add_nonneg (sub_nonneg.mpr ht') (sq_nonneg _)))
  change a^2 ≤ _
  nlinarith

/-- This bound also works on arbitrary subsequences of problem sizes. -/
theorem energy_clock_sq (hn : 0 < n) {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    (energy n α - fixedMean n m / n)^2 ≤ α / n + (α - m / (n:ℝ))^2 := by
  have hN : (n:ℝ) ≠ 0 := by positivity
  unfold energy
  rw [← sub_div, div_pow]
  refine le_trans (div_le_div_of_nonneg_right
    (clock_sq hn (mul_nonneg hα (Nat.cast_nonneg n)) m) (sq_nonneg _)) ?_
  exact le_of_eq (by field_simp)

theorem tendsto_clock {N M : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hN : Tendsto N atTop atTop) (hM : Tendsto (fun i => (M i:ℝ) / N i) atTop (𝓝 α)) :
    Tendsto (fun i => energy (N i) α - fixedMean (N i) (M i) / N i) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => α / (N i:ℝ) + (α - (M i:ℝ) / N i)^2) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := α)).div_atTop (tendsto_natCast_atTop_atTop.comp hN)).add
      (((tendsto_const_nhds (x := α)).sub hM).pow 2)
    simpa [Function.comp_def] using h
  have hup : Tendsto (fun i => √(α / (N i:ℝ) + (α - (M i:ℝ) / N i)^2)) atTop (𝓝 0) :=
    by simpa using ht.sqrt
  have h := (hN.eventually (eventually_gt_atTop 0)).mono fun i hi =>
    abs_le.mp (abs_le_sqrt (energy_clock_sq hi hα (M i)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hup.neg) hup
    (h.mono fun _ hi => hi.1) (h.mono fun _ hi => hi.2)

theorem tendsto_energy_iff {N M : ℕ → ℕ} {α b : ℝ} (hα : 0 ≤ α)
    (hN : Tendsto N atTop atTop) (hM : Tendsto (fun i => (M i:ℝ) / N i) atTop (𝓝 α)) :
    Tendsto (fun i => energy (N i) α) atTop (𝓝 b) ↔
    Tendsto (fun i => fixedMean (N i) (M i) / N i) atTop (𝓝 b) := by
  have h := tendsto_clock hα hN hM
  constructor
  · intro he
    simpa using he.sub h
  · intro hf
    simpa using h.add hf

end Response.SATModel

#print axioms Response.SATModel.energy_clock_sq
#print axioms Response.SATModel.tendsto_clock
#print axioms Response.SATModel.tendsto_energy_iff
