module

public import HighTemperature
public import Mathlib.Analysis.PSeries
@[expose] public section

/-!
# A common high-temperature window for free and periodic chains

One summable power series bounds the row sum for every finite size.
With the uniform prior, the expected squared overlap tends to zero.
-/

namespace SpinChain
open Real MeasureTheory GaussianFloor FiniteField Filter
noncomputable section
variable {L : ℕ} {σ : ℝ}

def decay (σ : ℝ) (n : ℕ) := ((n : ℝ) ^ (-σ)) ^ 2

theorem decay_sum (hs : 1 / 2 < σ) : Summable (decay σ) := by
  have he : decay σ = fun n : ℕ => (n : ℝ) ^ (-σ * 2) := by
    funext n
    rw [decay, ← Real.rpow_mul_natCast (Nat.cast_nonneg n), Nat.cast_ofNat]
  rw [he, Real.summable_nat_rpow]
  linarith

theorem decay_subsum (hs : 1 / 2 < σ) (S : Finset (Fin L)) (f : Fin L → ℕ)
    (hi : Set.InjOn f S) :
    ∑ i ∈ S, decay σ (f i) ≤ ∑' n, decay σ n := by
  rw [← Finset.sum_image hi]
  exact (decay_sum hs).sum_le_tsum _ (fun _ _ => sq_nonneg _)

private theorem side (periodic : Bool) (β : ℝ) (hs : 1 / 2 < σ) (e : Fin L → Edge L)
    (hi : ∀ i j, (e i).1 < (e i).2 → (e j).1 < (e j).2 →
      (e i).2.val - (e i).1.val = (e j).2.val - (e j).1.val → i = j) :
    ∑ i, amplitude periodic β σ (e i) ^ 2 ≤ 2 * β ^ 2 * ∑' n, decay σ n := by
  let S := Finset.univ.filter (fun i => (e i).1 < (e i).2)
  let d (i : Fin L) := (e i).2.val - (e i).1.val
  have hd : Set.InjOn d S := fun i h j k => hi i j (Finset.mem_filter.mp h).2
    (Finset.mem_filter.mp k).2
  have he : Set.InjOn (fun i => L - d i) S := by
    intro i h j k h'
    have h₁ := (e i).2.isLt
    have h₂ := (e j).2.isLt
    apply hd h k
    simp only [d] at h' ⊢
    omega
  have hsum : (∑ i, amplitude periodic β σ (e i) ^ 2) =
      ∑ i ∈ S, β ^ 2 * decay σ (dist periodic (e i)) := by
    unfold S
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold amplitude decay
    split <;> simp [mul_pow]
  rw [hsum, ← Finset.mul_sum, mul_comm 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ S, (decay σ (d i) + decay σ (L - d i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h : dist periodic (e i) = d i ∨ dist periodic (e i) = L - d i := by
        simp only [dist, d]
        split <;> omega
      rcases h with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, two_mul]
      exact add_le_add (decay_subsum hs S _ hd) (decay_subsum hs S _ he)

private theorem row (periodic : Bool) (β : ℝ) (hs : 1 / 2 < σ) (x : Fin L) :
    ∑ j, Hot.weight (amplitude periodic β σ) x j ≤ 4 * β ^ 2 * ∑' n, decay σ n := by
  have h₁ := side periodic β hs (fun j => (x,j))
    (by intro i j hi hj h; simp only [Fin.lt_def] at *; omega)
  have h₂ := side periodic β hs (fun j => (j,x))
    (by intro i j hi hj h; simp only [Fin.lt_def] at *; omega)
  unfold Hot.weight
  rw [Finset.sum_add_distrib]
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

/-- A high-temperature window independent of size and of the choice
between free and periodic distance, for every exponent above one half. -/
theorem high_temperature (hs : 1 / 2 < σ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, |β| ≤ β₀ → ∀ L : ℕ, 0 < L → ∀ periodic : Bool,
      expect periodic β σ (fun _ : Spin L => 1) (fun z => overlap z ^ 2) ≤ 2 / (L : ℝ) := by
  let T := ∑' n, decay σ n
  have ht : 0 ≤ T := tsum_nonneg fun _ => sq_nonneg _
  have hp : 0 < 128 * (T + 1) := by positivity
  refine ⟨√(1 / (128 * (T + 1))), by positivity, ?_⟩
  intro β hb L hL periodic
  refine Hot.graph (amplitude periodic β σ) hL fun i => (row periodic β hs i).trans ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs, Real.sq_sqrt (by positivity), le_div_iff₀ hp] at h
  change 4 * β ^ 2 * T ≤ _
  nlinarith [sq_nonneg β]

/-- Vanishing overlap in the high-temperature window, even for sequences
that change the boundary convention and temperature within the window. -/
theorem overlap_vanishes (hs : 1 / 2 < σ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ (β : ℕ → ℝ) (p : ℕ → Bool), (∀ L, |β L| ≤ β₀) →
      Tendsto (fun L => expect (p L) (β L) σ (fun _ : Spin L => 1) (fun z => overlap z ^ 2))
        atTop (nhds 0) := by
  obtain ⟨β₀, h₀, h⟩ := high_temperature hs
  refine ⟨β₀, h₀, ?_⟩
  intro β p hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_natCast_atTop_atTop.const_div_atTop (2 : ℝ)) ?_ ?_
  · refine Eventually.of_forall fun L => ?_
    unfold expect annealed pair Covariance.mean Covariance.base
    refine integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => ?_
    exact mul_nonneg (mul_nonneg (tilt_nonneg (fun _ => zero_le_one) _ _ _)
      (tilt_nonneg (fun _ => zero_le_one) _ _ _)) (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with L hL
    exact h _ (hb L) L hL (p L)

end
end SpinChain
