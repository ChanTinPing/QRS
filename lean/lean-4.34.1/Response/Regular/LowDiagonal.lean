module

public import Response.Regular.LowTail
@[expose] public section

open Real Finset Filter Topology MeasureTheory Response.Regular.Pivot
open Response.Regular.Mesh
open scoped Classical
noncomputable section
namespace Response.Regular.Low

theorem diagonal {d : ℕ} (f : ℕ → ℕ → ℝ → ℝ) {v A : ℝ} (h : v < A)
    (lim : ∀ N m : ℕ → ℕ, Tendsto N atTop atTop → Tendsto m atTop atTop →
      (∀ j, N j*(d+1) = m j*2) →
      Tendsto (fun j => √(N j:ℝ) * (1/((j:ℝ)+1))) atTop atTop →
      Tendsto (fun j => f (N j) (m j) (1/((j:ℝ)+1))) atTop (𝓝 v)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, N*(d+1) = m*2 → f N m ε + ε ≤ A := by
  by_contra hb
  have bad (j : ℕ) : ∃ N m : ℕ, (j+1)^4*2 ≤ N ∧ N*(d+1) = m*2 ∧
      A < f N m (1/((j:ℝ)+1)) + 1/((j:ℝ)+1) := by
    by_contra! h
    exact hb ⟨_,by positivity,eventually_atTop.mpr ⟨(j+1)^4*2,fun N hN m => h N m hN⟩⟩
  choose N m big slots fail using bad
  have size (j : ℕ) : j ≤ N j ∧ j ≤ m j := by
    have e := big j
    have a := slots j
    have t : j + 1 ≤ (j+1)^4 := Nat.le_self_pow (by decide) _
    rw [Nat.mul_add,Nat.mul_one] at a
    omega
  have hn := tendsto_atTop_mono (fun j => (size j).1) tendsto_id
  have hm := tendsto_atTop_mono (fun j => (size j).2) tendsto_id
  have large : Tendsto (fun j => √(N j:ℝ) * (1/((j:ℝ)+1))) atTop atTop := by
    refine tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro i
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ (i:ℝ)+1)).trans ?_
    rw [← sq,Real.le_sqrt (by positivity) (by positivity),← pow_mul]
    exact_mod_cast (show (i+1)^(2*2) ≤ N i by change (i+1)^4 ≤ N i; have := big i; omega)
  have e := ge_of_tendsto ((lim N m hn hm slots large).add
    tendsto_one_div_add_atTop_nhds_zero_nat) (Eventually.of_forall fun j => (fail j).le)
  exact h.not_ge (by simpa using e)

end Response.Regular.Low
