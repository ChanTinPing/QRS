module

public import Response.Regular.TwinLaw
public import Response.Regular.ProfilePorts
@[expose] public section

open Finset Real Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Twin
variable {C V E : Type} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V] [Fintype E]
    {n : ℕ} {p η : ℝ} {g : FixedInput C n p}

theorem empirical_compare (P : StarProfile V E g η) {x : StarTape V C (n+1)}
    (h : x ∈ typeSet V P.t) (N : 0 < Fintype.card V)
    {f : StarWord C (n+1) → ℝ} (hf : ∀ y, 0 ≤ f y) :
    (∑ v, f (x v))/(Fintype.card V:ℝ) ∈ Set.Icc
      (exp (-η) * Probe.avg g.law f) (exp η * Probe.avg g.law f) := by
  have typ : Typical V P.l (histogram x) := by rw [(mem_filter.mp h).2]; exact P.typ
  rw [empirical_sum P.l x typ, mul_div_cancel_left₀ _ (by positivity)]
  simp only [Probe.avg,mul_sum,← mul_assoc,Set.mem_Icc]
  constructor
  · refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (hf y)
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos η)]
    exact (P.rel y).1
  · exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (P.rel y).2 (hf y)

theorem empirical_share (P : StarProfile V E g η) {x : StarTape V C (n+1)}
    (h : x ∈ typeSet V P.t) (N : 0 < Fintype.card V) (i : C) :
    |((Fintype.card C:ℝ)/Fintype.card V) * (∑ v, share i (x v))-1| ≤ exp η-1 := by
  have b := empirical_compare P h N (f:=share i) (by intro y; unfold share; positivity)
  have nn := Nat.cast_nonneg (α:=ℝ) (Fintype.card C)
  have l := mul_le_mul_of_nonneg_left b.1 nn
  have u := mul_le_mul_of_nonneg_left b.2 nn
  have e : (Fintype.card C:ℝ) * Probe.avg g.law (share i) = 1 := share_uniform g.star_pos i
  rw [mul_left_comm,e,mul_one] at l
  rw [mul_left_comm _ (exp η),e,mul_one] at u
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply abs_le.mpr
  constructor
  · linarith only [l,add_one_le_exp η,add_one_le_exp (-η)]
  · linarith only [u]

end Response.Regular.Twin
