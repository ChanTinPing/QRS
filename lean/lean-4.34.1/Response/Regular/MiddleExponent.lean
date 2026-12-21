module

public import Response.Regular.CellExponent
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem middle_exponent {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ d, MiddleBand k d →
      ∀ x : Fin k → Fin k → ℝ, Overlap.Bistochastic x →
      (∃ i j, δ ≤ x i j) → (∃ i, ∀ j, x i j ≤ 1-δ) →
      (∑ i, ∑ j, cellExponent k d (x i j)) ≤ 0.606/k := by
  have g := (log_grows (show Tendsto (fun i : ℕ => i) atTop atTop from tendsto_id)).const_mul_atTop
    (sq_pos_of_pos hδ)
  filter_upwards [uniform_ordinary_window,g.eventually (eventually_ge_atTop 512)] with k w hb
  intro d m x b l r
  obtain ⟨win,y⟩ := w d m
  have card : (k:ℝ) = Fintype.card (Fin k) := by rw [Fintype.card_fin]
  have q := Overlap.gap win b card hδ hu ht hb l r
  rw [matrix_exponent (by linarith [win.size] : 2 < (k:ℝ)) d card b]
  change 2*annealed k d + _ ≤ _
  exact (add_le_add (mul_le_mul_of_nonneg_left y (by norm_num : (0:ℝ) ≤ 2)) q).trans_eq (by ring)

theorem middle_transfer {k P Q M : ℝ}
    (bound : P ≤ 0.606/k) (gain : Q ≤ -(0.65/k)) (leak : M ≤ 0.004/k) :
    P+Q+M ≤ -(0.04/k) := by
  exact (add_le_add (add_le_add bound gain) leak).trans_eq (by ring)

end Response.Regular
