module

public import SATTaggedCap
public import SATTaggedMix
@[expose] public section

/-! Jointly account for the signed price on row intensities and the
downward-corrected blue prices. Rounding a cap down is not admissible. -/
namespace Response.SATSign.Tagged.Packing
open Response.SAT Set Finset
local notation "refPrior" => Response.SATModel.Boundary.prior

def capOK (c : Cut) (A T : ℕ) :=
  (List.range 170).all (fun i => capCheck A T i (c.cap i))

theorem Cut.paid {c : Cut} {A T : ℕ} {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (hm : 0.393 ≤ mixed Γ 2 0) (ha : R Γ 0 ≤ ux A) (ht : R Γ 1 ≤ ux T)
    (h : capOK c A T = true) {L : List ℕ} {ξ η : ℤ}
    (h₁ : ∑ i ∈ range 170, (c.gp i:ℝ)*R Γ i ≤
      (ξ:ℝ)*R Γ 0 + (η:ℝ)*R Γ 1 + read L (fun i => rowP Γ (i+1)))
    (h₂ : (c.z:ℝ) + ((ξ:ℝ)*R Γ 0 + (η:ℝ)*R Γ 1) +
        read L (fun i => rowP Γ (i+1)) +
        (∑ i ∈ range 170, (c.gq i:ℝ)*unitCost Γ (i+1)) ≤ 0) :
    (c.z:ℝ) + (∑ i ∈ range 170, c.fee Γ i) ≤ 0 := by
  simp only [capOK,List.all_eq_true,List.mem_range] at h
  unfold Cut.fee
  rw [sum_add_distrib,← add_assoc]
  rw [add_assoc (c.z:ℝ)] at h₂
  exact le_trans (add_le_add (add_le_add le_rfl h₁)
    (sum_le_sum fun i hi => cost_pay (h i (mem_range.mp hi)) hc hm ha ht le_rfl)) h₂
#print axioms Cut.paid
end Response.SATSign.Tagged.Packing