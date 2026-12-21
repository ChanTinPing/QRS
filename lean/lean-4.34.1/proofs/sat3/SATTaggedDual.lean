module

public import SATTaggedRPrice
public import SATTaggedPrior
@[expose] public section

/-! The three prices are signed. Scale up by 10²⁴ to avoid any
floating-point division, or even integer rounding, in the final test. -/
namespace Response.SATSign.Tagged.Packing
open Response.SAT Set Finset
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior

structure Cut where
  z : ℤ
  gp : ℕ → ℤ
  gq : ℕ → ℕ
  cap : ℕ → ℕ

noncomputable def Cut.fee (c : Cut) (Γ : ChannelLaw) (i : ℕ) :=
  (c.gp i:ℝ)*R Γ i + (c.gq i:ℝ)*(B Γ i - (c.cap i:ℝ)/10^12*D Γ i)

def Cut.a (c : Cut) (p : Profile) (β i : ℕ) : ℤ :=
  10^24 * (p.A.getD i 0:ℤ) - 10^12 * β * c.gp i

def Cut.b (c : Cut) (p : Profile) (β i : ℕ) : ℤ :=
  10^24 * (p.B.getD i 0:ℤ) - 10^12 * β * c.gq i

def Cut.d (c : Cut) (p : Profile) (β i : ℕ) : ℤ :=
  (β:ℤ) * c.gq i * c.cap i - 10^24 * (p.C.getD i 0:ℤ)

theorem Cut.ident (c : Cut) (p : Profile) (β : ℕ) (Γ : ChannelLaw) (i : ℕ) :
    10^24 * face Γ p.A p.B p.C i - 10^12*(β:ℝ)*c.fee Γ i =
      (c.a p β i:ℝ) * R Γ i + (c.b p β i:ℝ)*B Γ i + (c.d p β i:ℝ)*D Γ i := by
  unfold Cut.fee Cut.a Cut.b Cut.d face coeff R r B D
  push_cast
  ring

theorem Cut.sum_ident (c : Cut) (p : Profile) (β : ℕ) (Γ : ChannelLaw) :
    10^24*p.income Γ - 10^12*(β:ℝ)*(∑ i ∈ range p.r, c.fee Γ i) =
      (∑ i ∈ range p.r, (c.a p β i:ℝ) * R Γ i) +
      (∑ i ∈ range p.r, (c.b p β i:ℝ) * B Γ i) +
      (∑ i ∈ range p.r, (c.d p β i:ℝ) * D Γ i) := by
  rw [Profile.income,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => c.ident p β Γ i

def Cut.tally (c : Cut) (p : Profile) (β a A t T : ℕ) (π : ℤ) : ℤ :=
  firstPrice (c.a p β) a A t T 168 +
  12000000000 * ceilingSum (c.b p β) 0 170 +
  56000000000 * ceilingSum (c.d p β) 0 170 -
  10^24 * β * c.z + 10^36 * (π+p.t)

def Cut.passes (c : Cut) (p : Profile) (β a A t T : ℕ) (π : ℤ) :=
  decide (p.r = 170 ∧ 1280036*c.tally p β a A t T π < 74000 * 10^48)

set_option maxHeartbeats 800000 in
theorem Cut.sound (c : Cut) {p : Profile} (hp : Accepted p) (β : ℕ)
    {a A t T : ℕ} {π : ℤ} (hπ : priorCheck p π = true)
    (ticket : c.passes p β a A t T π = true)
    {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) (hm : 0.393 ≤ mixed Γ 2 0)
    (ha : R Γ 0 ∈ Icc ((a:ℝ)/((1000000000000:ℕ):ℝ)) ((A:ℝ)/((1000000000000:ℕ):ℝ)))
    (ht : R Γ 1 ∈ Icc ((t:ℝ)/((1000000000000:ℕ):ℝ)) ((T:ℝ)/((1000000000000:ℕ):ℝ)))
    (fee : (c.z:ℝ) + (∑ i ∈ range 170, c.fee Γ i) ≤ 0) :
    Frame.kappa rate Γ < 0.74 := by
  rw [Cut.passes,decide_eq_true_eq] at ticket
  have hg := prior_paid p π hπ
  have h := mass_price hp hc
  rw [hp.scale,Nat.cast_ofNat] at hg h
  have hR := Rprice (c.a p β) 168 ha ht
  have hB := Bprice hc hm (c.b p β) 170
  have hD := Dprice hc hm (c.d p β) 170
  have hI := c.sum_ident p β Γ
  rw [ticket.1] at hI
  have hF := mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg (α:=ℝ) β)
  have hT := Int.cast_lt (R:=ℝ) |>.mpr ticket.2
  unfold Cut.tally at hT
  push_cast at hT hR
  have hu : p.base+(p.t:ℝ)/1000000000000 + p.income Γ/1000000000000 < 0.74/12.80036 := by
    linarith only [hg,hR,hB,hD,hI,hF,hT]
  exact lt_of_le_of_lt h (lt_of_lt_of_le (mul_lt_mul_of_pos_left hu
    (mul_pos (by norm_num) rate_pos)) (by linarith only [speed]))

#print axioms Cut.sound
end Response.SATSign.Tagged.Packing