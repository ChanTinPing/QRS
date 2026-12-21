module

public import RegularNearWindow
public import Response.Regular.Boundary
public import Response.Regular.ResidualProfileLight
@[expose] public section

/-! The positive warning-rate window implies the numerical residual-load
conditions. At the locator the certified warning root supplies the
fixed-point input. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Response.Regular.PairingLimit

theorem rateWindow_degree_close :
    ∀ᶠ k : ℕ in atTop, ∀ u p, Twin.RateWindow k (u+2) p →
      |((u+1:ℕ):ℝ)-2*k*log k| ≤ 2*log k := by
  have top : Tendsto (fun k : ℕ => k) atTop atTop := tendsto_id
  filter_upwards [(log_grows top).eventually (eventually_ge_atTop (5:ℝ)),
    (log_ratio top).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1700))] with k hl small
  intro u p w
  have lower : 0 ≤ deficit k (u+2) := by linarith only [small, w.2.2.1]
  have upper := w.2.2.2
  unfold deficit at lower upper
  push_cast at lower upper ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem rateWindow_weightScale :
    ∀ᶠ k : ℕ in atTop, ∀ u p, Twin.RateWindow k (u+2) p →
      FixedInput (Fin k) (u+1) p → 0 < 1-2*p ∧ Residual.weightScale k (u+1) p ≤ 1 := by
  filter_upwards [rateWindow_degree_close, Residual.weight_scales 2] with k degree scales
  intro u p w g
  have eq := g.equation
  rw [Fintype.card_fin] at eq
  exact scales (u+1) p (degree u p w) ⟨w.1, eq⟩

theorem fixed_input_of_bracket {k d : ℕ} {p : ℝ} (hk : 2 ≤ k)
    (bracket : p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)))
    (equation : (1-k*p)*Z p k d = Y p k d) :
    FixedInput (Fin k) d p := by
  have kr : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have kpos : 0 < (k:ℝ) := by linarith
  have ksub : 0 < (k:ℝ)-1 := by linarith
  obtain ⟨lo, hi⟩ := bracket
  unfold endpoint at lo hi
  rw [div_le_iff₀ kpos] at lo
  rw [le_div_iff₀ kpos] at hi
  have ppos : 0 < p := by
    have h : (3/5:ℝ)/((k:ℝ)-1) < 1 := (div_lt_iff₀ ksub).mpr (by linarith)
    nlinarith
  have cap : (k:ℝ)*p < 1 := by
    have h : 0 < (2/5:ℝ)/((k:ℝ)-1) := by positivity
    linarith
  have p_lt : p < 1 := by nlinarith only [cap, mul_nonneg ppos.le (show 0 ≤ (k:ℝ)-1 by linarith)]
  refine ⟨by simpa only [Fintype.card_fin], ?_, ?_, ?_, by simpa only [Fintype.card_fin]⟩
  · intro a
    cases a
    · simpa only [plantedLetter, Fintype.card_fin] using sub_pos.mpr cap
    · exact ppos
  · rw [Fintype.card_fin, q]
    have drop : (k:ℝ)*p^2 < k*p := by
      nlinarith only [mul_pos (mul_pos kpos ppos) (sub_pos.mpr p_lt)]
    linarith
  · rw [Fintype.card_fin]
    exact Z_positive (by omega) ppos.le p_lt cap.le

theorem fixed_input_of_warningRoot {k u : ℕ} {p : ℝ} (hk : 2 ≤ k)
    (h : warningRoot k (u+2) p) : FixedInput (Fin k) (u+1) p := by
  have eq := (eq_div_iff h.2.1.ne').mp h.2.2.1
  exact fixed_input_of_bracket hk h.1 (by simpa only [show u+2-1 = u+1 by omega] using eq)

theorem locator_window_fixedInput :
    ∀ᶠ k : ℕ in atTop, ∀ u p, u+2 = locator k → 3 ≤ u+2 →
      warningRoot k (u+2) p → 0 < warningRate k (u+2) p →
      Twin.RateWindow k (u+2) p ∧ FixedInput (Fin k) (u+1) p := by
  filter_upwards [boundary_certificate, eventually_ge_atTop (2:ℕ)] with k b hk
  intro u p degree hdegree h hp
  obtain ⟨_, cap, _, approx⟩ := (b (u+2) hdegree).2.2 degree
  have lower := (abs_le.mp (approx p h)).2
  have kpos : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact ⟨⟨h.1, hp, by linarith only [lower, mul_pos kpos hp], cap.trans (by norm_num)⟩, fixed_input_of_warningRoot hk h⟩

end Response.Regular.PairingLimit
