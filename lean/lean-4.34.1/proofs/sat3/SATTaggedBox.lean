module

public import SATTaggedBudget
@[expose] public section

/-! Jointly increasing endpoint readout of the first two probabilities.
The second coordinate is capped by the first before taking a corner. -/
noncomputable section
namespace Response.SATSign.Tagged
open Set Real
open Response.SAT

def two (a t : ℝ) := 1-2*exp (-a)+exp (-(2*a-t))

theorem two_y {a t T : ℝ} (h : t ≤ T) : two a t ≤ two a T := by
  unfold two
  exact add_le_add le_rfl (exp_le_exp.mpr (by linarith only [h]))

theorem two_x {a A t : ℝ} (ht : t ≤ a) (ha : a ≤ A) : two a t ≤ two A t := by
  have he (b : ℝ) : exp (-(2*b-t)) = exp (-b)^2 * exp t := by
    rw [sq,← exp_add,← exp_add]
    congr 1
    ring
  have hv : (exp (-a)+exp (-A))*exp t ≤ 2 := by
    rw [add_mul,← exp_add,← exp_add]
    linarith only [exp_le_one_iff.mpr (by linarith only [ht] : -a+t ≤ 0),
      exp_le_one_iff.mpr (by linarith only [ht,ha] : -A+t ≤ 0)]
  have h := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg ha)))
  rw [two,two,he,he]
  linarith only [h]

theorem two_bounds {a t A T x y : ℝ} (hx : x ∈ Icc a A) (hy : y ∈ Icc t T) (hyx : y ≤ x) :
    two a (min t a) ≤ two x y ∧ two x y ≤ two A (min T A) :=
  ⟨(two_x (min_le_right _ _) hx.1).trans (two_y ((min_le_left _ _).trans hy.1)),
   (two_x hyx hx.2).trans (two_y (le_min hy.2 (hyx.trans hx.2)))⟩

theorem warning_box {Γ : ChannelLaw} {a t A T l b f g : ℝ}
    (ha : r Γ 1 ∈ Icc a A) (ht : r Γ 2 ∈ Icc t T)
    (hl : l ≤ 1-exp (-a)) (hb : b ≤ two a (min t a))
    (hf : 1-exp (-A) ≤ f) (hg : two A (min T A) ≤ g)
    (hl₀ : 0 ≤ l) (hb₀ : 0 ≤ b) (hf₁ : f ≤ 1) (hg₁ : g ≤ 1) :
    WarningBox Γ l b f g := by
  have h : r Γ 2 ≤ r Γ 1 := blue_anti Γ (by decide : 1 ≤ 2) le_rfl
  obtain ⟨htl,hth⟩ := two_bounds ha ht h
  refine ⟨hl₀,hb₀,hf₁,hg₁,?_,?_⟩
  · rw [row_one]
    exact ⟨hl.trans (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg ha.1)) 1),
      (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg ha.2)) 1).trans hf⟩
  · rw [row_two]
    exact ⟨hb.trans htl,hth.trans hg⟩

#print axioms warning_box
end Response.SATSign.Tagged