module

public import CriticalQueryTrueResidualForestChordBonferroni
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

def chordBinomialPartial (q : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range (m+1),(-1:ℝ)^j*((q.choose j:ℝ)*p^j)

theorem chord_binomial_complete (q : ℕ) (p : ℝ) :
    chordBinomialPartial q p q=(1-p)^q := by
  rw [show (1-p)=(-p)+1 by ring,add_pow]
  unfold chordBinomialPartial
  apply sum_congr rfl
  intro j hj
  rw [neg_eq_neg_one_mul,mul_pow,one_pow,mul_one]
  ring

theorem chord_geom_half (α : ℝ) (hα : 0≤α) (hα1 : α≤1/2) (k : ℕ) :
    (∑ j ∈ range k,α^j)≤2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ']
    simp only [pow_succ',←mul_sum,pow_zero]
    linarith only [mul_le_mul_of_nonneg_left ih hα,hα1]

/-- Direct binomial no-chord polynomial with a geometric omitted-term
budget. Valid all the way down to a sample with fewer chords than the
chosen fixed Bonferroni order. -/
theorem chord_binomial_truncated (q : ℕ) (p : ℝ) (m : ℕ)
    (hp : 0≤p) (hsmall : (q:ℝ)*p≤1/2) :
    |chordBinomialPartial q p m-(1-p)^q|≤2*((q:ℝ)*p)^(m+1) := by
  have h0 : 0≤(q:ℝ)*p := mul_nonneg (Nat.cast_nonneg _) hp
  rw [←chord_binomial_complete]
  by_cases hqm : q≤m
  · have he : chordBinomialPartial q p q=chordBinomialPartial q p m := by
      unfold chordBinomialPartial
      apply sum_subset (range_subset_range.mpr (Nat.add_le_add_right hqm 1))
      intro j hj hj0
      have hh : q<j := by have hh := mem_range.not.mp hj0; omega
      rw [Nat.choose_eq_zero_of_lt hh]
      simp
    rw [he,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (pow_nonneg h0 _)
  · let f := fun j=> (-1:ℝ)^j*((q.choose j:ℝ)*p^j)
    have hpart : chordBinomialPartial q p q=chordBinomialPartial q p m+
      ∑ j ∈ range (q-m),f (m+1+j) := by
      have h : (m+1)+(q-m)=q+1 := by omega
      change (∑ j ∈ range (q+1),f j)=(∑ j ∈ range (m+1),f j)+_
      rw [←h,sum_range_add]
    rw [hpart]
    have he : chordBinomialPartial q p m-(chordBinomialPartial q p m+∑ j ∈ range (q-m),f (m+1+j)) =
        -(∑ j ∈ range (q-m),f (m+1+j)) := by ring
    rw [he,abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ range (q-m),((q:ℝ)*p)^(m+1+j) := by
        apply sum_le_sum
        intro j hj
        unfold f
        rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity),mul_pow]
        have hh : (q.choose (m+1+j):ℝ)≤(q:ℝ)^(m+1+j) := by exact_mod_cast Nat.choose_le_pow q (m+1+j)
        exact mul_le_mul_of_nonneg_right hh (pow_nonneg hp _)
      _ = ((q:ℝ)*p)^(m+1)*(∑ j ∈ range (q-m),((q:ℝ)*p)^j) := by
        rw [mul_sum]
        exact sum_congr rfl (fun j hj=>by rw [pow_add])
      _ ≤ ((q:ℝ)*p)^(m+1)*2 := mul_le_mul_of_nonneg_left
        (chord_geom_half _ h0 hsmall _) (pow_nonneg h0 _)
      _ = _ := by ring

end
end JSP960.CriticalQuery.FixedSample
