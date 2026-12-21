module

public import ZigzagProfileTests
@[expose] public section

/-! Bookkeeping for passing to an arbitrary sequence of menu types. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Residue FibreRepair
variable {n b u x : ℕ → ℕ} {w : ℕ → ℝ} {a : ℝ}

theorem take_order (h : OrderAt n w a) (hu : Tendsto u atTop atTop) :
    OrderAt (n ∘ u) (w ∘ u) a := ⟨hu.eventually h.pos,h.rate.comp hu⟩

theorem take_peak (h : Peak n b a) (hu : Tendsto u atTop atTop) :
    Peak (n ∘ u) (b ∘ u) a := ⟨h.large.comp hu,h.size.comp hu,take_order h.amount hu⟩

theorem down_one (h : Peak n b a) : Peak n (fun i => b i-1) (a+1) := by
  refine ⟨h.large,?_,peak_expected_previous h⟩
  have hs := h.size.sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (large_log.comp h.large))
  rw [sub_zero] at hs
  apply hs.congr'
  filter_upwards [h.big.eventually (eventually_ge_atTop 1)] with i hi
  rw [Nat.cast_sub (by exact_mod_cast hi : 1 ≤ b i),Nat.cast_one,sub_div,Function.comp_apply]

theorem new_base (h : OrderAt n w a) (hn : Tendsto n atTop atTop)
    (hx : OrderAt n (fun i => (x i:ℝ)) 1) : OrderAt x w a := by
  refine ⟨h.pos,?_⟩
  have he := h.rate.div hx.rate one_ne_zero
  rw [div_one] at he
  apply he.congr'
  filter_upwards [(large_log.comp hn).eventually (eventually_gt_atTop 0)] with i hi
  exact div_div_div_cancel_right₀ (show log (n i) ≠ 0 from hi.ne') _ _

theorem old_base (h : OrderAt x w a) (hx : Tendsto x atTop atTop)
    (hu : OrderAt n (fun i => (x i:ℝ)) 1) : OrderAt n w a := by
  refine ⟨h.pos,?_⟩
  have he := h.rate.mul hu.rate
  rw [mul_one] at he
  apply he.congr'
  filter_upwards [(large_log.comp hx).eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_div_cancel₀ (show log (x i) ≠ 0 from hi.ne')

theorem peak_on_part (h : Peak n b a) (hx : OrderAt n (fun i => (x i:ℝ)) 1)
    {d : ℝ} (hd : OrderAt n (fun i => expected (x i) (b i)) d)
    (hl : Tendsto x atTop atTop) : Peak x b d := by
  refine ⟨hl,?_,new_base hd h.large hx⟩
  have he := h.size.div hx.rate one_ne_zero
  rw [div_one] at he
  apply he.congr'
  filter_upwards [(large_log.comp h.large).eventually (eventually_gt_atTop 0)] with i hi
  exact div_div_div_cancel_right₀ (show log (n i) ≠ 0 from hi.ne') _ _

#print axioms peak_on_part
end Response.Zigzag.Replica.Profile
