module

public import Response.Regular.Critical
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem Z_third {p : ℝ} (hp : 0 ≤ p) (r j : ℕ) (cap : r*p ≤ 1) :
    Z p r j ≤ term₁ p r j - term₂ p r j + term₃ p r j := by
  have h := (evolves_Z p).compare (evolves_terms p 1 (-1) 1)
    (by simp [term₁,term₂,term₃,Z,hit])
    (by
      intro k
      match k with
      | 0 | 1 | 2 => norm_num [Z,hit,term₁,term₂,term₃]
      | k+3 =>
        simp only [Z,hit,term₁,term₂,term₃,pow_zero,Nat.cast_succ]
        rw [← sub_nonneg]
        ring_nf
        positivity)
    hp r j cap
  simpa [sub_eq_add_neg] using h

variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ} {p : ι → ℝ}

/-- This hypothesis includes the whole bracket and permits a moving
point. No convergence of the normalized wildcard probability is required. -/
def InBand (r : ι → ℕ) (p : ι → ℝ) (f : Filter ι) : Prop :=
  ∀ᶠ i in f, 0 ≤ 1-r i*p i ∧ (r i:ℝ)*(1-r i*p i) ≤ 2

theorem band_of_interval (hr : Tendsto r f atTop)
    (m : ∀ᶠ i in f, p i ∈ Set.Icc (endpoint (r i) (3/5)) (endpoint (r i) (2/5))) :
    InBand r p f := by
  filter_upwards [m,hr.eventually (eventually_ge_atTop 2)] with i g k
  have h : 2 ≤ (r i:ℝ) := by exact_mod_cast k
  have a : 0 < (r i:ℝ) := by linarith
  have b : 0 < (r i:ℝ)-1 := by linarith
  obtain ⟨lo,hi⟩ := g
  unfold endpoint at lo hi
  rw [div_le_iff₀ a] at lo
  rw [le_div_iff₀ a] at hi
  have c : 0 ≤ 2/5/((r i:ℝ)-1) := by positivity
  have d : (r i:ℝ)*(3/5/((r i:ℝ)-1)) ≤ 2 := by field_simp; linarith
  constructor
  · linarith
  · nlinarith

theorem band_scaled (hr : Tendsto r f atTop) (h : InBand r p f) :
    Tendsto (fun i => (r i:ℝ)*p i) f (𝓝 1) := by
  have b := ((inverse_size hr).const_mul 2).const_sub 1
  norm_num at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b tendsto_const_nhds ?_ ?_
  · filter_upwards [h,large_size hr] with i g k
    have a : 0 < (r i:ℝ) := by linarith
    field_simp
    linarith only [g.2]
  · filter_upwards [h] with i g
    linarith only [g.1]

theorem band_decay (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f)
    (n : ℕ) : Tendsto (fun i => (r i:ℝ)^(2*n)*(1-n*p i)^(j i)) f (𝓝 1) := by
  refine avoid_limit hr hj (fun i => n*p i) n ?_ ?_
  · have b := (band_scaled hr h).const_mul (n:ℝ)
    rw [mul_one] at b
    exact b.congr' (Eventually.of_forall fun i => by ring)
  · have b := (log_ratio hr).const_mul (-2*n:ℝ)
    rw [mul_zero] at b
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b tendsto_const_nhds ?_ ?_
    · filter_upwards [h,large_size hr] with i g k
      have a : 0 < (r i:ℝ) := by linarith
      have c := mul_le_mul_of_nonneg_right g.2
        (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (log_nonneg k.le))
      field_simp
      linarith only [c]
    · filter_upwards [h,large_size hr] with i g k
      linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) g.1) (log_nonneg k.le)]

end Response.Regular
