module

public import SATTaggedIncome
public import SATTaggedProfile
@[expose] public section

/-! The exact integral bound discharged by each accepted finite mesh. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Set Finset MeasureTheory
open Response.SAT
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior

def Profile.base (p : Profile) :=
  (read p.U (fun i => (lawMoment refPrior i)^2) -
    read p.V (fun i => (lawMoment refPrior i)^2)) / (p.S:ℝ)

def Profile.income (p : Profile) (Γ : ChannelLaw) :=
  ∑ i ∈ range p.r, face Γ p.A p.B p.C i

theorem income_nonneg {p : Profile} (hv : p.valid = true) (Γ : ChannelLaw) :
    0 ≤ p.income Γ := by
  simp only [Profile.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at hv
  exact sum_nonneg fun i hi => face_nonneg Γ (hv.1.1.1.2 i (mem_range.mp hi))

set_option maxHeartbeats 1200000 in
theorem core_integral (p : Profile) (hk : matchKernel p.K = true) (hs : p.S = 1000000000000)
    {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) :
    rate * (∫ u : Input, p.core u.1.val (Real.sqrt u.2.val) ∂MidCut.law Γ) =
      rate * p.base + ((p.D:ℝ)/p.Q)/p.S * p.income Γ := by
  let L := line p.S ((p.D:ℝ)/p.Q) p.A p.B p.C p.K
  let μ := MidCut.law Γ
  have hi (i : ℕ) (_ : i ∈ range p.r) : Integrable (L i) μ :=
    compact_int (cont_line _ _ _ _ _ _ _)
  have hp : Integrable (fun u : Input => signed p.S p.U p.V (1-u.1.val)) μ :=
    compact_int (((cont_eval p.U).sub (cont_eval p.V)).div_const _)
  change rate * (∫ u : Input, signed p.S p.U p.V (1-u.1.val) +
      ∑ i ∈ range p.r, L i u ∂μ) = _
  rw [integral_add hp (integrable_finsetSum _ hi),integral_finsetSum _ hi,mul_add,mul_sum]
  congr 1
  · unfold signed μ
    rw [integral_div,integral_sub (compact_int (cont_eval p.U))
      (compact_int (cont_eval p.V)),prior_eval hc,prior_eval hc]
    rfl
  · rw [Profile.income,mul_sum]
    exact sum_congr rfl fun i _ => line_eval hk hs Γ p.A p.B p.C _ i

structure Accepted (p : Profile) : Prop where
  valid : p.valid = true
  assembly : p.cols = assembled p.A p.B p.C p.N p.b
  guarded : p.guarded = true
  matched : matchKernel p.K = true
  scale : p.S = 1000000000000
  discount : (p.D:ℝ)/p.Q ≤ rate

theorem mass_price {p : Profile} (ht : Accepted p)
    {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) :
    Frame.kappa rate Γ ≤ 2 * rate * (p.base + (p.t:ℝ)/p.S + p.income Γ/p.S) := by
  have h := profile_sound p ht.valid ht.assembly ht.guarded hc
  have he := core_integral p ht.matched ht.scale hc
  have hu := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ht.discount (Nat.cast_nonneg p.S)) (income_nonneg ht.valid Γ)
  change 2*rate * (∫ u : Input, Frame.dust u ∂MidCut.law Γ) ≤ _
  refine le_trans (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) rate_pos.le)) ?_
  rw [mul_assoc, mul_add rate, he]
  simp only [div_eq_mul_inv] at *
  linarith only [hu]

#print axioms mass_price
end Response.SATSign.Tagged.Packing