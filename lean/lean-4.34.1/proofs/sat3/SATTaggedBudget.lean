module

public import SATTaggedEarly
public import SATTaggedReadouts
@[expose] public section

/-! The surviving cost splits into one affine early term, one j=3 cell
that also pays half its adjacent product, and the tail from 4 through J+3. -/
noncomputable section
namespace Response.SATSign.Tagged
open Response.SAT Finset
open Response.SATModel.Boundary (rate)
local notation "refPrior" => Response.SATModel.Boundary.prior

structure WarningBox (Γ : ChannelLaw) (a b A B : ℝ) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  A1 : A ≤ 1
  B1 : B ≤ 1
  P₁ : a ≤ rowP Γ 1 ∧ rowP Γ 1 ≤ A
  P₂ : b ≤ rowP Γ 2 ∧ rowP Γ 2 ≤ B

def early (Γ : ChannelLaw) := 0.1416008*rowP Γ 1*(1+rowP Γ 2)

set_option maxHeartbeats 1200000 in
theorem cost_budget {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (hf : Γ = transform rate Γ) (hm : 0.393 ≤ mixed Γ 2 0)
    {a b A B : ℝ} (h : WarningBox Γ a b A B) (J : ℕ) :
    early Γ + (1-A)*(1+b)*unitCost Γ 1 + (1-B)*a*unitCost Γ 2 +
      cost (4000/141) b (rowP Γ 3) (unitCost Γ 3) ((1-B)*unitCost Γ 2) +
      (∑ i ∈ range J, cost (1000/47) 0 (rowP Γ (i+4)) (unitCost Γ (i+4)) 0) ≤
        priorMean - mixed Γ 2 0 := by
  have hH : 0.1416008 ≤ 1-2*priorMean := by linarith only [mean_bounds.2]
  have h₀ : rowQ Γ 0 = 0 := by rw [rowQ,row_zero];ring
  have hw := row_estimate hc hf hm (J+1)
  rw [estimate,h₀,row_zero,sum_range_succ',← add_assoc,add_right_comm] at hw
  refine le_trans ?_ hw
  exact add_le_add (early_rows hH (row_nonneg Γ 1) (row_nonneg Γ 2) (row_nonneg Γ 3)
    (row_le Γ 3) (unit_nonneg hc hm (by decide : 0 < 1)) (unit_nonneg hc hm (by decide : 0 < 2))
    (unit_nonneg hc hm (by decide : 0 < 3)) h.a0 h.P₁.1 h.P₁.2 h.A1 h.b0 h.P₂.1 h.P₂.2 h.B1)
    (sum_le_sum fun i _ => regular_row hH)

def affineCost (K b P Q D p q z : ℝ) :=
  cost K b P Q D + costP K b P Q D*(p-P) + costQ K b P Q*(q-Q) + costD P D*(z-D)

structure Pilot (P Q : ℝ) : Prop where
  p0 : 0 ≤ P
  p1 : P ≤ 0.18
  q0 : 0 ≤ Q
  q1 : Q ≤ 0.018

theorem affine_budget {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (hf : Γ = transform rate Γ) (hm : 0.393 ≤ mixed Γ 2 0)
    {a b A B : ℝ} (h : WarningBox Γ a b A B) (J : ℕ)
    (P Q : ℕ → ℝ) (h₀ : Pilot (P 3) (Q 3))
    (h₁ : ∀ i ∈ range J, Pilot (P (i+4)) (Q (i+4))) :
    early Γ + (1-A)*(1+b)*unitCost Γ 1 + (1-B)*a*unitCost Γ 2 +
      affineCost (4000/141) b (P 3) (Q 3) ((1-B)*Q 2)
        (rowP Γ 3) (unitCost Γ 3) ((1-B)*unitCost Γ 2) +
      (∑ i ∈ range J, affineCost (1000/47) 0 (P (i+4)) (Q (i+4)) 0
        (rowP Γ (i+4)) (unitCost Γ (i+4)) 0) ≤
        priorMean - mixed Γ 2 0 := by
  refine le_trans ?_ (cost_budget hc hf hm h J)
  refine add_le_add (add_le_add le_rfl ?_) (sum_le_sum fun i hi => ?_)
  · exact cost_tangent (by norm_num) (by norm_num) h.b0
      (h.P₂.1.trans (row_small hc hm (by decide))) (row_nonneg Γ 3)
      (row_small hc hm (by decide)) h₀.p0 h₀.p1 h₀.q0 h₀.q1 _ _ _
  · have hi' := h₁ i hi
    exact cost_tangent (by norm_num) (by norm_num) le_rfl (by norm_num)
      (row_nonneg Γ (i+4)) (row_small hc hm (by omega))
      hi'.p0 hi'.p1 hi'.q0 hi'.q1 _ _ _

#print axioms affine_budget
end Response.SATSign.Tagged