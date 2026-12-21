module

public import SATEnergyFixedWindowStarVarRows
@[expose] public section

/-! Sum over the actual pair of Poisson arm counts, without an
integrability assumption on a supremum over all stars. -/
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000
set_option Elab.async false

variable {m n d : ℕ} {Γ : SignedReports d}


variable {f : Flag → ℝ} {err : ℕ → ℝ}

theorem var_account (h : CountableFixed d Γ) (hf : Measurable f) (hi : Integrable f edgeFlags)
    {g : ∀ m n, rawPair m n → ℝ} (hg : ∀ m n, Integrable (g m n) (pairLaw m n))
    (hs : ∀ m, Summable (fun n => (armCost n).toReal * ∫ x,g m n x ∂pairLaw m n))
    (ht : Summable (fun m => (armCost m).toReal * ∑' n, (armCost n).toReal * ∫ x,g m n x ∂pairLaw m n))
    (he : ∀ m : ℕ, Summable (fun n => (armCost n).toReal * err (n+m)))
    (hm : Summable (fun m : ℕ => (armCost m).toReal * ∑' n, (armCost n).toReal * err (n+m)))
    (hp : varPoint Γ f err g) :
    (∑' t, starCharge Γ false t) ≤ 3 * Boundary.density * (∫ z,f z ∂edgeFlags) +
      (∑' m, (armCost m).toReal * ∑' n, (armCost n).toReal * ∫ x,g m n x ∂pairLaw m n) +
      (∑' m, (armCost m).toReal * ∑' n, (armCost n).toReal * err (n+m)) := by
  obtain ⟨hr,hx⟩ := arms_price hf hi
  obtain ⟨hrow,hsum,hwhole⟩ := sum_rows (revenue_m hf) hr
  obtain ⟨hcharge,hct⟩ := tbl_charge h
  rw [hx] at hwhole
  refine hasSum_le (fun m=>?_) hcharge ((hwhole.add ht.hasSum).add hm.hasSum)
  simp only [← mul_add]
  have hh := ((hsum m).hasSum.add (hs m).hasSum).add (he m).hasSum
  exact hasSum_le (fun n=>physical_ticket_bound h (hrow m n) (hg m n) hp)
    (hct m).hasSum (hh.mul_left (armCost m).toReal)

#print axioms var_account
end Response.SATModel.ReverseReport.Cavity
end
