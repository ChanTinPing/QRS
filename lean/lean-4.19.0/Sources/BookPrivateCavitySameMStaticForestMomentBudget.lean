module

public import BookPrivateCavitySameMStaticForestSummable
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators Topology

noncomputable def forestProfile (i m l L : ℕ) : ℝ :=
  ((L+1:ℕ):ℝ)^m*((i+L:ℕ):ℝ)^(m+l)*(117/125:ℝ)^L

noncomputable def forestMomentConst (s : ℕ) : ℝ :=
  (13/5:ℝ)^s*(∑ i∈Finset.range (s+1),∑' L : ℕ,forestProfile i (2*s) (2*s) L)

theorem forestProfile_nonneg (i m l L : ℕ) : 0≤forestProfile i m l L := by
  unfold forestProfile
  positivity

theorem forest_profile_tsum_nonneg (i m l : ℕ) : 0≤∑' L : ℕ,forestProfile i m l L :=
  tsum_nonneg (forestProfile_nonneg i m l)

theorem forest_moment_const_nonneg (s : ℕ) : 0≤forestMomentConst s := by
  unfold forestMomentConst
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun i _=>forest_profile_tsum_nonneg i (2*s) (2*s)

theorem forest_mass_sum_le (w : ℕ→ℕ→ℝ) (d C : ℝ) (hD : 1≤d) (hC : 0≤C)
    (s K : ℕ) (hw : ∀ i∈Finset.range (s+1),∀ L∈Finset.range (K+1),
      w i L≤C*((13/5:ℝ)*d)^i*forestProfile i (2*s) (2*s) L) :
    (∑ i∈Finset.range (s+1),∑ L∈Finset.range (K+1),w i L) ≤ C*forestMomentConst s*d^s := by
  have hBase : 1≤(13/5:ℝ)*d := by linarith
  have hGrow (i : ℕ) (hi : i∈Finset.range (s+1)) : ((13/5:ℝ)*d)^i≤((13/5:ℝ)*d)^s :=
    pow_le_pow_right₀ hBase (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hRows (i : ℕ) (hi : i∈Finset.range (s+1)) :
      (∑ L∈Finset.range (K+1),w i L)≤C*((13/5:ℝ)*d)^s*(∑' L : ℕ,forestProfile i (2*s) (2*s) L) := by
    calc
      _ ≤ ∑ L∈Finset.range (K+1),C*((13/5:ℝ)*d)^s*forestProfile i (2*s) (2*s) L := by
        apply Finset.sum_le_sum
        intro L hL
        exact (hw i hi L hL).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hGrow i hi) hC) (forestProfile_nonneg _ _ _ _))
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        have hd : 0≤d := (by norm_num : (0:ℝ)≤1).trans hD
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (marked_forest_profile_summable i (2*s) (2*s)).sum_le_tsum _ (fun L _=>forestProfile_nonneg _ _ _ _)
  exact (Finset.sum_le_sum hRows).trans_eq (by
    rw [←Finset.mul_sum]
    unfold forestMomentConst
    rw [mul_pow]
    ring)

end JSP960.BookPrivateCavity.SameM
