module

public import ZigzagShadowWindow
@[expose] public section

/-! A uniform second moment for a prescribed subfamily of labels.
Applied to discarded vertices this controls the *centered* missing count. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Shadow
variable {n b : ℕ}

def hits (T : Finset (Label n b)) (G : Graph n) := ∑ s ∈ T, miss (inside s.val) G
def meanHits (T : Finset (Label n b)) := (T.card:ℝ) / 2^(b.choose 2)

theorem variance_sub (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (hs : Cover.subtotal n b 2 0 ≤ 1) (T : Finset (Label n b)) :
    ∑ G : Graph n, (hits T G - meanHits T)^2 ≤
      Fintype.card (Graph n) * (2*meanHits T) := by
  let D := (2:ℝ)^(b.choose 2)
  have hd : 0 < D := by unfold D;positivity
  have hh (s : Label n b) : ∑ t : Label n b, overlap s t ≤ D + D := by
    have hu (t : Label n b) :
        overlap s t ≤ (if s = t then D else 0) +
          (if t ∈ Hazard.near s then D * Hazard.plain s t else 0) := by
      by_cases h : s = t
      · subst t
        have hne : s ∉ Hazard.near s := by simp [Hazard.near]
        rw [ite_eq_left rfl,ite_eq_right hne,overlap,inter_self,(mem_powersetCard.mp s.property).2]
        unfold D
        linarith
      rw [ite_eq_right h,zero_add,overlap]
      split
      · rw [Hazard.plain]
        unfold D
        rw [mul_div_cancel₀ _ (by positivity)]
        linarith
      rename_i hn
      have ht : (s.val ∩ t.val).card < 2 := by
        by_contra! h'
        exact hn (mem_filter.mpr ⟨mem_univ _,Ne.symm h,h'⟩)
      simp [Nat.choose_eq_zero_of_lt ht]
    refine le_trans (sum_le_sum (fun t _ => hu t)) ?_
    rw [sum_add_distrib,← sum_filter,← sum_filter,← mul_sum]
    have hi : univ.filter (fun t => t ∈ Hazard.near s) = Hazard.near s := by
      ext t
      simp only [mem_filter,mem_univ,true_and]
    rw [hi]
    have h' := mul_le_mul_of_nonneg_left ((Hazard.plain_sum g he s).trans hs) hd.le
    rw [mul_one] at h'
    have hj : univ.filter (fun t => s = t) = {s} := by
      ext t
      simp only [mem_filter,mem_univ,true_and,mem_singleton,eq_comm]
    rw [hj,sum_singleton]
    exact add_le_add le_rfl h'
  have hv : ∑ G : Graph n, (D * (hits T G - meanHits T))^2 =
      Fintype.card (Graph n) * ∑ s ∈ T, ∑ t ∈ T, overlap s t := by
    have heq (G : Graph n) : D * (hits T G - meanHits T) = ∑ s ∈ T, Zigzag.excess s G := by
      simp only [hits,meanHits,Zigzag.excess,sum_sub_distrib,← mul_sum,sum_const,
        nsmul_eq_mul,mul_one,mul_sub,D]
      rw [mul_div_cancel₀ _ (by positivity)]
    simp only [heq,sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [sum_comm]
    exact sum_congr rfl fun t _ => by simpa only [mul_comm] using covariance s t
  have hr (s : Label n b) : ∑ t ∈ T, overlap s t ≤ D + D := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ T) ?_) (hh s)
    intro t _ _
    exact sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  simp only [mul_pow,← mul_sum] at hv
  apply le_of_mul_le_mul_left _ (pow_pos hd 2)
  refine le_trans hv.le (le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun s _ => hr s) (by positivity)) ?_)
  rw [sum_const,nsmul_eq_mul,meanHits]
  unfold D
  exact le_of_eq (by field_simp;ring)

#print axioms variance_sub
end Response.Zigzag.Replica.Shadow
