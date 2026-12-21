module

public import SATDotRayPrior
public import Mathlib.Algebra.BigOperators.Field
public import Response.SATModel.Pulse
@[expose] public section

/-! The reported input is the product of two independent copies.
Its inverse moment is certified using only the same 122 old
upper chords as the finite window proof. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Perspective
open Finset Response.SAT Response.SATSign.DotMoment
open Response.SATModel (moment power_budget invMoment)
open Response.SATModel.Boundary (prior in_box)
open Response.SATModel.Field (mult_moment)

def ρ := pushScalar mult_cont prior prior
def report (μ : ChannelLaw) := pushPair mult_cont μ μ

theorem report_calibrated {μ : ChannelLaw} (h : Calibrated prior μ) :
    Calibrated ρ (report μ) := h.push h mult_cont mult_affine

private def first : ℕ := ((List.range' 1 122).map (fun j => rayUpper j ^2)).sum
set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem initial : ∑ j ∈ Ico 1 123, moment ρ j ≤ 0.384 := by
  have hh : first ≤ 384*10^17 := by decide +kernel
  have hh' : (first:ℝ) ≤ 384*10^17 := by exact_mod_cast hh
  have he : first = ∑ j ∈ Ico 1 123, rayUpper j ^2 := by
    unfold first
    rw [← List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]
  rw [he,Nat.cast_sum] at hh'
  calc
    _ ≤ ∑ j ∈ Ico 1 123, (↑(rayUpper j^2) : ℝ)/10^20 := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hj₀,hj₁⟩ := mem_Ico.mp hj
      rw [ρ,mult_moment,← pow_two,Nat.cast_pow]
      have h := pow_le_pow_left₀ (gramOldMoment_nonneg prior j)
        (ray_prior hj₀ (by omega)).2.2 2
      rw [div_pow,← pow_mul] at h
      exact h
    _ ≤ _ := by rw [← sum_div]; linarith only [hh']

private theorem budget (n : ℕ) : ∑ j ∈ range n, moment ρ j ≤ 1.41 := by
  let m := max n 123
  have hm : 123 ≤ m := le_max_right _ _
  have hk : moment prior 122 ≤ 0.003 := by
    apply (ray_prior (by decide : 1 ≤ 122) le_rfl).2.2.trans
    have h : rayUpper 122 ≤ 30000000 := by decide +kernel
    have h' : (rayUpper 122:ℝ) ≤ 30000000 := by exact_mod_cast h
    linarith only [h']
  have htail : ∑ j ∈ Ico 123 m, moment ρ j ≤ 0.003 * 5 := by
    calc
      _ ≤ ∑ j ∈ Ico 123 m, 0.003 * moment prior j := by
        apply sum_le_sum
        intro j hj
        have h' := (mem_Ico.mp hj).1
        rw [ρ,mult_moment]
        exact mul_le_mul_of_nonneg_right
          ((gramOldMoment_antitone prior (j:=122) (k:=j) (by omega)).trans hk)
          (gramOldMoment_nonneg prior j)
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (sum_le_sum_of_subset_of_nonneg
          (show Ico 123 m ⊆ range m from fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
          (fun j _ _ => (Response.SATModel.moment_mem prior j).1)).trans
          (power_budget.mpr in_box.2 m)
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (le_max_left n 123))
    (fun j _ _ => (Response.SATModel.moment_mem ρ j).1))
  have hzero : moment ρ 0 = 1 := by simp [moment]
  rw [← sum_range_add_sum_Ico _ hm,← sum_range_add_sum_Ico _ (by decide : 1 ≤ 123),
    sum_range_one,hzero]
  linarith only [htail,initial]

theorem odds_bound : Regular ρ ∧ invMoment ρ ≤ 1.41 := power_budget.mp budget

#print axioms odds_bound
#print axioms report_calibrated
end Response.SATSign.Middle.NorthFinite.Perspective
