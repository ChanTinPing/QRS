module

public import ERMixLowSmall
public import ERMixLowLarge
@[expose] public section

/-! Collective low-disclosure entropy bounds for a calibrated grid,
with explicit errors uniform over the degree window. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real

variable (h : Scale k d) (B : Finset (Fin k)) (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1))
  (hB : ∀ a ∈ B, t G a a ≤ 0.000001)

include hw hB

theorem low_small (_hb : (B.card:ℝ)/k < 1/2) :
    E G d (fun s => entropyMass (TG h.hk G B s)) ≤
      ((B.card:ℝ)/k) * log (((B.card:ℝ)/k) + exp (-0.9*log k)) :=
  Low.entropy_small G h B (add_pos_of_nonneg_of_pos (Low.frac_nn B) (exp_pos _))
    (Low.second_small G h B hw hB)

theorem low_large (hb : (1/2:ℝ) ≤ (B.card:ℝ)/k) :
    E G d (fun s => entropyMass (TG h.hk G B s)) ≤
      ((B.card:ℝ)/k) * log ((B.card:ℝ)/k) +
        0.01*(1-(B.card:ℝ)/k+1/k) + 0.1*(log k/k)*(∑ a ∈ B, ∑ b ∈ B, cov G a b ^ 2) := by
  rw [add_assoc]
  exact (Low.entropy_variance G h B hb).trans (add_le_add le_rfl (Low.variance_large G h B hw hB))

#print axioms low_small
#print axioms low_large
end Response.ERLower.Mixed
