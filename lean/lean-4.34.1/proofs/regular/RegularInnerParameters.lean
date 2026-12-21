module

public import RegularCentralLow
public import RegularTiltLight
@[expose] public section

/-! Uniform low-overlap uniqueness, room for the hard ring, and positivity
of both local-limit constants in the inner window. -/
open Filter Finset Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked Equiv Real

theorem inner_parameters {δ : ℝ} (hd : 0 < δ) (tiny : 5*δ ≤ 1/10^22) :
    ∀ᶠ k : ℕ in atTop, ∀ u p, Twin.RateWindow k (u+2) p → FixedInput (Fin k) (u+1) p →
      20 ≤ k ∧ 2*k ≤ u+1 ∧ 20*(u+1) < k^2 ∧ (k:ℝ)⁻¹ < 5*δ ∧
        LowOverlap (Fin k) (u+1) p (5*δ) ∧
        0 < singleConstant k (u+1) p ∧ 0 < pairConstant k (u+1) p := by
  have top : Tendsto (fun i : ℕ => i) atTop atTop := tendsto_id
  have inv : Tendsto (fun i : ℕ => (i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have pos : 0 < 5*δ := by positivity
  filter_upwards [window_sizes, uniform_low_overlap 2 pos tiny,
    (log_grows top).eventually (eventually_ge_atTop 10),
    (log_ratio top).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1700)),
    inv.eventually (gt_mem_nhds pos)] with k sizes low l q big
  intro u p win g
  obtain ⟨hk,_,s⟩ := sizes u p win
  have z : 20 ≤ (k:ℝ) := by exact_mod_cast hk
  have a : 0 ≤ deficit k (u+2) := by linarith only [q,win.2.2.1]
  have b := win.2.2.2
  unfold deficit at a b
  push_cast at a b
  have bound : 2*(k:ℝ) ≤ u+1 := by
    nlinarith only [b,z,l,mul_le_mul_of_nonneg_left l (by linarith : 0 ≤ (k:ℝ))]
  have eq := g.equation
  rw [Fintype.card_fin] at eq
  refine ⟨hk,by exact_mod_cast bound,s,big,low _ _ ?_ win.1 eq,?_⟩
  · push_cast
    exact abs_le.mpr ⟨by linarith only [b,l],by linarith only [a,l]⟩
  obtain ⟨hc,_,he⟩ := planted_constants ⟨0,by omega⟩ g hk s win
  have h := (exp_pos _).trans_eq he.symm
  exact ⟨hc,(div_pos_iff_of_pos_right (pow_pos hc 2)).mp h⟩

#print axioms inner_parameters
end Response.Regular.PairingLimit.Planted
