module

public import Response.SATGraph.Recenter
@[expose] public section

/-!
# The fixed-law repair radius is sharp already on one letter

If the event for a particular letter is deterministic at every original
address, the mean excess of that letter can only be removed at addresses
where it is present. This forces the very same correction radius even
for arbitrary, address-dependent changes to the table.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph.Centered

variable {A I : Type} [Fintype A] [Fintype I] {p : Probe.Law A}
  {μ : Probe.Law I} (P : I → Probe.Law A) (Q : Centered μ p)

theorem price_of_atom (a : A) (hp : 0 < p.w a) {ρ : ℝ} (hr : 0 ≤ ρ)
    (old : avg μ (fun i => (P i).w a) = p.w a + ρ)
    (pure : ∀ i, (P i).w a = 0 ∨ (P i).w a = 1)
    {u : ℝ} (loss : ∀ i, (P i).w a - (Q.row i).w a ≤ u) :
    ρ/(ρ+p.w a) ≤ u := by
  have hh (i : I) : (1-u) * (P i).w a ≤ (Q.row i).w a := by
    rcases pure i with h|h
    · rw [h,mul_zero]
      exact (Q.row i).nonneg a
    have e := loss i
    rw [h] at e
    rw [h,mul_one]
    linarith
  have h := Probe.mono μ hh
  rw [Probe.scale,old,Q.cal] at h
  rw [div_le_iff₀ (add_pos_of_nonneg_of_pos hr hp)]
  linarith

end Response.SATGraph.Centered
