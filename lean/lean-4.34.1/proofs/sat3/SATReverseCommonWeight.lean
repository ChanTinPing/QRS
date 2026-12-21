module

public import SATReverseSocketLaw
@[expose] public section

/-! Common comparison of the two incoming-bit branches at an actual
edge with outgoing bit zero.  Use one unnormalized common prior, so
the only division is the live reverse-bit mass independent of depth. -/

noncomputable section
open Set
namespace Response.SATModel.ReverseReport

def live00 (x y : ℝ) : ℝ := (1-x)*(1-y)/(1-x*y)
def live01 (x y : ℝ) : ℝ := (1-x)*y/(1-x*y)
def commonZeroWeight (x y : ℝ) : ℝ := (1-x)*(y*(1-y))

theorem denominator_live {x y : ℝ} (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1) :
    1-x*y ∈ Ioc 0 1 := by
  have hxy : x*y ≤ x := mul_le_of_le_one_right hx.1 hy.2.le
  exact ⟨sub_pos.mpr (hxy.trans_lt hx.2),sub_le_self _ (mul_nonneg hx.1 hy.1)⟩

theorem commonZero_live (x y : ℝ) (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1) :
    0 ≤ commonZeroWeight x y ∧
      commonZeroWeight x y ≤ live00 x y ∧ commonZeroWeight x y ≤ live01 x y := by
  have hx0 := sub_nonneg.mpr hx.2.le
  have hy0 := sub_nonneg.mpr hy.2.le
  have hd := denominator_live hx hy
  have h₀ : (1-x)*(1-y) ≤ live00 x y := by
    apply (le_div_iff₀ hd.1).mpr
    exact mul_le_of_le_one_right (mul_nonneg hx0 hy0) hd.2
  have h₁ : (1-x)*y ≤ live01 x y := by
    apply (le_div_iff₀ hd.1).mpr
    exact mul_le_of_le_one_right (mul_nonneg hx0 hy.1) hd.2
  refine ⟨mul_nonneg hx0 (mul_nonneg hy.1 hy0),?_⟩
  unfold commonZeroWeight
  exact ⟨(mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hy0 hy.2.le) hx0).trans h₀,
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hy.1 (sub_le_self 1 hy.1)) hx0).trans h₁⟩

theorem liveZero_forward_upper (x y : ℝ) (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1) :
    live00 x y + live01 x y ≤ (1-x)/(1-y) := by
  have hd := denominator_live hx hy
  have hv : 1-y ≤ 1-x*y := by
    have := mul_le_of_le_one_left hy.1 hx.2.le
    linarith only [this]
  have h := div_le_div_of_nonneg_left (sub_nonneg.mpr hx.2.le) (sub_pos.mpr hy.2) hv
  convert h using 1
  unfold live00 live01
  rw [← add_div]
  congr 1
  ring

#print axioms commonZero_live
#print axioms liveZero_forward_upper
end Response.SATModel.ReverseReport
