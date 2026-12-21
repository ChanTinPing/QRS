module

public import Response.Regular.Moving
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem log_box {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y)/x ≤ log (x/y) ∧ log (x/y) ≤ (x-y)/y := by
  have p := div_pos hx hy
  constructor
  · refine le_trans ?_ (one_sub_inv_le_log_of_pos p)
    rw [inv_div]
    field_simp
    linarith
  · refine (log_le_sub_one_of_pos p).trans ?_
    field_simp
    linarith

variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ} {p : ι → ℝ}

theorem logarithmic_loss (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f) :
    Tendsto (fun i => r i*log (term₁ (p i) (r i) (j i)/Z (p i) (r i) (j i))) f
      (𝓝 (1/2)) := by
  have x := (moving_terms hr hj h).1
  have y := scaled_Z hr hj h
  have l := (moving_loss hr hj h).div x (by norm_num)
  have u := (moving_loss hr hj h).div y (by norm_num)
  rw [div_one] at l u
  have pos : ∀ᶠ i in f, 0 < term₁ (p i) (r i) (j i) ∧ 0 < Z (p i) (r i) (j i) := by
    filter_upwards [x.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
      y.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with i a b
    exact ⟨pos_of_mul_pos_right a (Nat.cast_nonneg _),pos_of_mul_pos_right b (Nat.cast_nonneg _)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l u ?_ ?_
  · filter_upwards [pos,large_size hr] with i g k
    have a : 0 < (r i:ℝ) := by linarith
    rw [Pi.div_apply]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (log_box g.1 g.2).1 a.le)
    field_simp
  · filter_upwards [pos,large_size hr] with i g k
    have a : 0 < (r i:ℝ) := by linarith
    rw [Pi.div_apply]
    refine (mul_le_mul_of_nonneg_left (log_box g.1 g.2).2 a.le).trans_eq ?_
    field_simp

theorem edge_correction {r : ℕ} (hr : 2 ≤ (r:ℝ)) {p : ℝ}
    (hp : 0 ≤ p) (cap : r*p ≤ 1) (small : (r:ℝ)*(1-r*p) ≤ 2) :
    0 ≤ log ((1-p)^2/(q p r*((r-1:ℝ)/r))) ∧
    log ((1-p)^2/(q p r*((r-1:ℝ)/r))) ≤ 16/(r:ℝ)^3 := by
  have a : 0 < (r:ℝ) := by linarith
  have b : p ≤ 1/2 := by nlinarith
  have c : 1/2 ≤ q p r := by unfold q; nlinarith
  have e : 1/2 ≤ (r-1:ℝ)/r := (le_div_iff₀ a).mpr (by linarith)
  let y := q p r*((r-1:ℝ)/r)
  have d : 1/4 ≤ y := by
    unfold y
    linarith [mul_le_mul c e (by norm_num) (show 0 ≤ q p r by linarith)]
  have l : 0 < y := by linarith
  have eq : (1-p)^2-y = (1-r*p)^2/r := by unfold y q; field_simp; ring
  have nt : 0 ≤ (1-r*p)^2/r := by positivity
  constructor
  · exact log_nonneg ((le_div_iff₀ l).mpr (by linarith))
  · refine (log_box (show 0 < (1-p)^2 by linarith) l).2.trans ?_
    rw [eq,div_le_div_iff₀ l (by positivity)]
    have g : ((r:ℝ)*(1-r*p))^2 ≤ 2^2 :=
      pow_le_pow_left₀ (mul_nonneg a.le (sub_nonneg.mpr cap)) small _
    field_simp
    linarith only [g,d]

end Response.Regular
