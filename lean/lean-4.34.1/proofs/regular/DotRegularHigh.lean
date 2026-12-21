module

public import DotRegularNegative
public import Response.Regular.DotOutsidePersistence
@[expose] public section

/-! Extend one strictly negative hard table to all higher fixed degrees
without an assumption of monotonicity across regular graph distributions. -/

open Filter Real
open scoped Topology
noncomputable section
namespace Response.Regular.DotOuter

theorem occupancy_mass_positive {k d : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hp : 0 < p) (cap : (k:ℝ)*p < 1) :
    0 < Response.Regular.Z p k d := by
  let a : ℝ := 1-(k:ℝ)*p
  have ae : (1-a)/k = p := by
    have kn : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    unfold a
    field_simp
    ring
  have ah : 0 ≤ a ∧ a ≤ 1 :=
    ⟨sub_nonneg.mpr cap.le,sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hp.le)⟩
  have kr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have e : 0 < 1-1/(k:ℝ) := sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℝ)<k)).mpr (by linarith))
  have L := Response.ER.lower hk (List.replicate d a) (fun u hu => by
    rw [List.eq_of_mem_replicate hu]
    exact ah)
  rw [regular_vertex_identity hk, ae] at L
  exact (pow_pos e d).trans_le (by simpa using L)

theorem occupancy_edge_positive {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hp : 0 < p) (cap : (k:ℝ)*p < 1) : 0 < Response.Regular.q p k := by
  have kr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have pl : p < 1 := by nlinarith
  unfold Response.Regular.q
  nlinarith [mul_lt_mul_of_pos_right cap hp]

theorem log_negative_iff_power {k d : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hp : 0 < p) (cap : (k:ℝ)*p < 1) :
    (log (Response.Regular.Z p k d) - (d:ℝ)/2*log (Response.Regular.q p k) < 0) ↔
      Response.Regular.Z p k d ^ 2 < Response.Regular.q p k ^ d := by
  rw [← log_lt_log_iff (pow_pos (occupancy_mass_positive hk hp cap) _) (pow_pos (occupancy_edge_positive hk hp cap) _),
    log_pow,log_pow]
  constructor <;> intro H <;> norm_num at H ⊢ <;> linarith

theorem regular_negative_all_above {k d₀ : ℕ} (hk : 3 ≤ k) (hd₀ : 0 < d₀)
    {p : ℝ} (hp : 0 < p) (cap : (k:ℝ)*p < 1)
    (thin : 5*term₂ p k d₀ ≤ term₁ p k d₀)
    (sign : log (Response.Regular.Z p k d₀) - (d₀:ℝ)/2*log (Response.Regular.q p k) < 0) :
    ∀ d≥d₀, Tendsto (cdf d k) (admissible d) (𝓝 0) := by
  intro d hD
  have hk' : 2 ≤ k := by omega
  have power := (log_negative_iff_power hk' hp cap).mp sign
  have all := (deficit_test_persists hk hp cap.le thin power (d-d₀)).2
  rw [Nat.add_sub_of_le hD] at all
  exact regular_negative_by_occupancy hk' (by omega) hp cap ((log_negative_iff_power hk' hp cap).mpr all)

#print axioms regular_negative_all_above
end Response.Regular.DotOuter

