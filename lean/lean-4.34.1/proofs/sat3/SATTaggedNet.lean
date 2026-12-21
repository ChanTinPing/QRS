module

public import SATTaggedFixedPay
public import SATTaggedStart
@[expose] public section

/-! Pay the shared tail once and reduce each box to three exceptional
rows and the affine site estimate. The folded tail constant is signed. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Response.SAT Set Finset
open Response.SATModel.Boundary (rate)
local notation "S" => 1000000000000
local notation "refPrior" => Response.SATModel.Boundary.prior

def Offer.start (o : Offer) (Γ : ChannelLaw) :=
  (o.z:ℝ) - (cFixed:ℝ) + (o.ξ:ℝ)*R Γ 0 + (o.η:ℝ)*R Γ 1 +
    o.p*rowP Γ 3 + o.q₁*unitCost Γ 1 + o.q₂*unitCost Γ 2 + o.q₃*unitCost Γ 3

theorem Offer.ledger (o : Offer) (Γ : ChannelLaw) :
    (o.c.z:ℝ) + ((o.ξ:ℝ)*R Γ 0 + (o.η:ℝ)*R Γ 1) +
        read o.L (fun i => rowP Γ (i+1)) +
        (∑ i ∈ range 170, (o.c.gq i:ℝ)*unitCost Γ (i+1)) =
      o.start Γ + ((cFixed:ℝ) + ∑ i ∈ range 167, fixed Γ i) := by
  have hn : o.L.length = 170 := by rfl
  rw [read, hn, add_assoc (_ + _) (∑ i ∈ range 170, coeff o.L i * rowP Γ (i+1)), ← sum_add_distrib, sum_range_succ' _ 169,
    sum_range_succ' _ 168,sum_range_succ' _ 167]
  have ht : (∑ i ∈ range 167, (coeff o.L (i+3)*rowP Γ (i+4) +
        (o.c.gq (i+3):ℝ)*unitCost Γ (i+4))) = ∑ i ∈ range 167, fixed Γ i := by
    refine sum_congr rfl fun i _ => ?_
    simp [fixed,coeff,L,c,Q,List.getD]
  rw [ht]
  have h₀ : coeff o.L 0 = 0 := by simp [coeff,L,List.getD]
  have h₁ : coeff o.L 1 = 0 := by simp [coeff,L,List.getD]
  rw [h₀,h₁]
  change (o.z:ℝ) + _ + (_ + ((o.p:ℝ)*rowP Γ 3 + o.q₃*unitCost Γ 3) +
    (0 * rowP Γ 2 + o.q₂*unitCost Γ 2) + (0 * rowP Γ 1 + o.q₁*unitCost Γ 1)) = _
  unfold Offer.start
  ring

def pPilot (j : ℕ) : ℝ := ux (pFixed.getD (j-1) 0)
def qPilot (j : ℕ) : ℝ := ux (qFixed.getD (j-1) 0)

def firstCharge (Γ : ChannelLaw) (a b A B : ℝ) :=
    early Γ + mixed Γ 2 0 - priorMean + (1-A)*(1+b)*unitCost Γ 1 +
    (1-B)*a*unitCost Γ 2 + affineCost (4000/141) b (pPilot 3) (qPilot 3) ((1-B)*qPilot 2)
      (rowP Γ 3) (unitCost Γ 3) ((1-B)*unitCost Γ 2)

theorem charge_plane {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) (hf : Γ = transform rate Γ)
    (hm : 0.393 ≤ mixed Γ 2 0) {a b A B : ℝ} (hw : WarningBox Γ a b A B) :
    firstCharge Γ a b A B + (∑ i ∈ range 167, plane Γ i) ≤ 0 := by
  have h₀ : Pilot (pPilot 3) (qPilot 3) := by
    change Pilot (ux 59891597155) (ux 2116784212)
    constructor <;> norm_num [ux]
  have h := affine_budget hc hf hm hw 167 pPilot qPilot h₀
    (fun i hi => (line_controls hi).1)
  unfold firstCharge
  change _ + (∑ i ∈ range 167, plane Γ i) ≤ _ at h
  linarith only [h]

theorem Offer.pay_start (o : Offer) {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (hf : Γ = transform rate Γ) (hm : 0.393 ≤ mixed Γ 2 0)
    {a b A B : ℝ} (hw : WarningBox Γ a b A B) (h : o.start Γ ≤ S * firstCharge Γ a b A B) :
    (o.c.z:ℝ) + ((o.ξ:ℝ)*R Γ 0 + (o.η:ℝ)*R Γ 1) +
        read o.L (fun i => rowP Γ (i+1)) +
        (∑ i ∈ range 170, (o.c.gq i:ℝ)*unitCost Γ (i+1)) ≤ 0 := by
  rw [ledger]
  linarith only [h,fixed_pay hc hm,charge_plane hc hf hm hw]

#print axioms Offer.pay_start
end Response.SATSign.Tagged.Packing