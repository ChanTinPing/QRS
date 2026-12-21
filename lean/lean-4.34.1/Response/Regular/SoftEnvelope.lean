module

public import Response.Regular.TwoActivities
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C D : Type*} [DecidableEq C] [Fintype C] [Fintype D]

def SoftEnvelope (proj : D → C) (p : D → ℝ) (S : Finset C) (k : ℝ) :=
  ∃ r : C → ℝ, (∀ i, 0 ≤ r i) ∧ (∑ i, r i) ≤ (1/2+1/10^16)/k ∧
    ∀ i ∈ S, (1-1/10^16)/k - r i ≤ marginal proj p i

omit [DecidableEq C] in
theorem profile_count {S : Finset C} {r : C → ℝ} (nr : ∀ i, 0 ≤ r i)
    {k : ℝ} (hk : 0 < k) (total : (∑ i, r i) ≤ (1/2+1/10^16)/k)
    {v : ℝ} (hv : 0 < v) :
    ((S.filter fun i => v/k < r i).card:ℝ) ≤ 1/v := by
  have u := (Finset.sum_le_sum (s:=S.filter fun i => v/k < r i)
    (fun i hi => (Finset.mem_filter.mp hi).2.le)).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => nr i)).trans total)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff_of_pos_right hk] at u
  exact (le_div_iff₀ hv).mpr (by linarith only [u])

theorem envelope_floors {proj : D → C} {p : D → ℝ} {S : Finset C} {k : ℝ}
    (hk : 0 < k) (env : SoftEnvelope proj p S k) :
    (∀ i ∈ S, (1/2-1/10^15)/k ≤ marginal proj p i) ∧
    (∃ R : Finset C, (R.card:ℝ) ≤ 10^16 ∧
      ∀ i ∈ S \ R, (1-1/10^15)/k ≤ marginal proj p i) ∧
    (∃ R : Finset C, R.card ≤ 16 ∧ ∀ i ∈ S \ R, (9/10)/k ≤ marginal proj p i) := by
  obtain ⟨r,n,total,l⟩ := env
  have floor {v c : ℝ} (h : c ≤ (1-1/10^16)-v) (i)
      (hi : i ∈ S \ S.filter (fun u => v/k < r u)) : c/k ≤ marginal proj p i := by
    obtain ⟨m,u⟩ := Finset.mem_sdiff.mp hi
    have e : r i ≤ v/k := le_of_not_gt fun a => u (Finset.mem_filter.mpr ⟨m,a⟩)
    refine le_trans ?_ (l i m)
    have w := div_le_div_of_nonneg_right h hk.le
    rw [sub_div] at w
    linarith only [w,e]
  refine ⟨?_,⟨_,?_,floor (v:=1/10^16) (by norm_num)⟩,
    ⟨_,?_,floor (v:=1/16) (by norm_num)⟩⟩
  · intro i hi
    have t := (Finset.single_le_sum (s:=Finset.univ) (f:=r) (fun j _ => n j)
      (Finset.mem_univ i)).trans total
    refine le_trans ?_ (l i hi)
    refine le_trans ?_ (sub_le_sub_left t _)
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by norm_num) hk.le
  · exact (profile_count n hk total (by norm_num : (0:ℝ) < 1/10^16)).trans (by norm_num)
  · have w := profile_count (S:=S) n hk total (by norm_num : (0:ℝ) < 1/16)
    norm_num at w
    exact_mod_cast w

end Response.Regular
