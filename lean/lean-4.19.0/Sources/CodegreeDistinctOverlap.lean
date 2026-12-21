module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Tactic
@[expose] public section

open scoped BigOperators

namespace JSP960.CodegreeDistinctOverlap

noncomputable section

/-!
A quantitative sum for the distinct-anchor classes in the book second moment.
The two anchor classes t = 0 and t = 1 are separate. The variables u and v
count cross anchor/tip incidences, and ell counts common tips. This is a
real-valued bound on the combinatorial profile majorants, not a survival
estimate for triangle removal.
-/

/-- The exponential-series weight for a common-tip count. -/
def tipWeight (r : ℝ) (ell : ℕ) : ℝ := r^ell / ell.factorial

/-- The anchor-only part of the profile majorant. The constant a is the
coefficient in the upper bound a * sqrt n on the inverse edge probability. -/
def anchorWeight (n k a : ℝ) (t u v : ℕ) : ℝ :=
  k^(u+v) * (a * Real.sqrt n)^(u*v) / n^(t+u+v)

def tipRate (n k a : ℝ) (t : ℕ) : ℝ :=
  k^2 * (a * Real.sqrt n)^t / n

/-- The normalized per-profile majorant, with reversed-role edges included. -/
def profileWeight (n k a : ℝ) (t u v ell : ℕ) : ℝ :=
  anchorWeight n k a t u v * tipWeight (tipRate n k a t) ell

private theorem sum_tipWeight_le_exp {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    (∑ ell ∈ Finset.range m, tipWeight r ell) ≤ Real.exp r := by
  have hs : Summable (tipWeight r) := NormedSpace.expSeries_div_summable r
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact hs.sum_le_tsum _ (fun i _ => by unfold tipWeight; positivity)

private theorem sum_positive_tipWeight_le {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    (∑ ell ∈ Finset.range (m + 1), if 0 < ell then tipWeight r ell else 0)
      ≤ r * Real.exp r := by
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_pos, ite_true, lt_self_iff_false, ite_false, add_zero]
  calc
    _ ≤ ∑ ell ∈ Finset.range m, r * tipWeight r ell := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hi1 : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hi : (i.factorial : ℝ) ≤ ((i+1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ i)
      calc
        tipWeight r (i+1) = r * (r^i / ((i+1).factorial : ℝ)) := by
          unfold tipWeight
          rw [pow_succ]
          ring
        _ ≤ r * tipWeight r i :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (pow_nonneg hr _) hi1 hi) hr
    _ = r * (∑ ell ∈ Finset.range m, tipWeight r ell) := by rw [Finset.mul_sum]
    _ ≤ r * Real.exp r := mul_le_mul_of_nonneg_left (sum_tipWeight_le_exp hr _) hr

private theorem basic_size_bounds {n k a : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (ha : 1 ≤ a) (hSparse : a * k^2 ≤ Real.sqrt n) :
    k ≤ n ∧ 0 ≤ tipRate n k a 0 ∧ tipRate n k a 0 ≤ 1 ∧
      0 ≤ tipRate n k a 1 ∧ tipRate n k a 1 ≤ 1 := by
  have hn' : 0 < n := by linarith
  have hk' : 0 < k := by linarith
  have ha' : 0 < a := by linarith
  have hS : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hS2 := Real.sq_sqrt hn'.le
  have hSn : Real.sqrt n ≤ n := by
    apply (Real.sqrt_le_left hn'.le).2
    nlinarith
  have hk2S : k^2 ≤ Real.sqrt n := by
    have hka := mul_le_mul_of_nonneg_right ha (sq_nonneg k)
    nlinarith
  refine ⟨?_, by unfold tipRate; positivity, ?_, by unfold tipRate; positivity, ?_⟩
  · nlinarith
  · unfold tipRate
    rw [pow_zero, mul_one]
    exact (div_le_one hn').2 (hk2S.trans hSn)
  · unfold tipRate
    rw [pow_one, div_le_one hn']
    nlinarith [mul_le_mul_of_nonneg_right hSparse hS]

private theorem anchorWeight_nonneg {n k a : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (ha : 0 ≤ a) (t u v : ℕ) : 0 ≤ anchorWeight n k a t u v := by
  unfold anchorWeight
  positivity

/-- Cross-role edges cannot compensate the loss of even one anchor/tip ID. -/
theorem disjoint_anchor_weight_bound {n k a : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k) (ha : 1 ≤ a)
    {u v : ℕ} (hu : u ≤ 2) (hv : v ≤ 2) (hcross : 0 < u + v) :
    anchorWeight n k a 0 u v ≤ a^4 * k^4 / n := by
  have hn' : 0 < n := by linarith
  have ha' : 0 ≤ a := by linarith
  have hk' : 0 ≤ k := by linarith
  have hS : 1 ≤ Real.sqrt n := by
    apply (Real.le_sqrt zero_le_one hn'.le).2
    simpa using hn
  have hExp1 : u*v ≤ 4 := Nat.mul_le_mul hu hv
  have hExp2 : u+v ≤ 4 := by omega
  have hExp3 : u*v ≤ 2 * (u+v-1) := by
    interval_cases u <;> interval_cases v <;> omega
  have haB : a^(u*v) ≤ a^4 := pow_le_pow_right₀ ha hExp1
  have hkB : k^(u+v) ≤ k^4 := pow_le_pow_right₀ hk hExp2
  have hsB : (Real.sqrt n)^(u*v) ≤ n^(u+v-1) := by
    calc
      _ ≤ (Real.sqrt n)^(2 * (u+v-1)) := pow_le_pow_right₀ hS hExp3
      _ = _ := by rw [pow_mul, Real.sq_sqrt hn'.le]
  unfold anchorWeight
  rw [zero_add]
  apply (div_le_iff₀ (pow_pos hn' _)).2
  calc
    k^(u+v) * (a * Real.sqrt n)^(u*v) =
       a^(u*v) * k^(u+v) * (Real.sqrt n)^(u*v) := by rw [mul_pow]; ring
    _ ≤ a^4 * k^4 * n^(u+v-1) := by
      gcongr
    _ = a^4 * k^4 / n * n^(u+v) := by
      have hpow : n^(u+v) = n^(u+v-1)*n := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hpow]
      field_simp [hn'.ne']

/-- Once one anchor is already shared, the full cross-role factor is at
most 1/n, under the same small-range hypothesis as the common-tip sum. -/
theorem shared_anchor_weight_bound {n k a : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (ha : 1 ≤ a) (hSparse : a*k^2 ≤ Real.sqrt n)
    {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) :
    anchorWeight n k a 1 u v ≤ 1 / n := by
  have hn' : 0 < n := by linarith
  have hKn := (basic_size_bounds hn hk ha hSparse).1
  have hMul : k^2 * (a * Real.sqrt n) ≤ n := by
    have h := mul_le_mul_of_nonneg_right hSparse (Real.sqrt_nonneg n)
    nlinarith [Real.sq_sqrt hn'.le]
  have hK2 : k / n^2 ≤ 1 / n := by
    apply (div_le_iff₀ (pow_pos hn' _)).2
    calc
      k ≤ n := hKn
      _ = 1 / n * n^2 := by field_simp [hn'.ne']
  have hK3 : k^2 * (a * Real.sqrt n) / n^3 ≤ 1 / n := by
    apply (div_le_iff₀ (pow_pos hn' _)).2
    calc
      k^2 * (a * Real.sqrt n) ≤ n := hMul
      _ ≤ n^2 := by nlinarith
      _ = 1 / n * n^3 := by field_simp [hn'.ne']
  interval_cases u <;> interval_cases v
  · simp [anchorWeight]
  · simpa [anchorWeight] using hK2
  · simpa [anchorWeight] using hK2
  · simpa [anchorWeight] using hK3

end

end JSP960.CodegreeDistinctOverlap

namespace JSP960.CodegreeDistinctOverlap

open scoped BigOperators

noncomputable section

/-- Omit the fully vertex-disjoint pair (t=u=v=ell=0), since that term
requires a relative 1+o(1) survival estimate and is not an overlap error. -/
def profileOverlap (n k a : ℝ) (t u v ell : ℕ) : ℝ :=
  if 0 < t+u+v+ell then profileWeight n k a t u v ell else 0

private theorem profile_sum_at_most {n k a : ℝ}
    (hn : 0 ≤ n) (hk : 0 ≤ k) (ha : 0 ≤ a) (hr : 0 ≤ tipRate n k a t)
    (u v m : ℕ) :
    (∑ ell ∈ Finset.range m, profileOverlap n k a t u v ell) ≤
      anchorWeight n k a t u v * Real.exp (tipRate n k a t) := by
  have hB := anchorWeight_nonneg hn hk ha t u v
  calc
    _ ≤ ∑ ell ∈ Finset.range m, profileWeight n k a t u v ell := by
      refine Finset.sum_le_sum (fun ell _ => ?_)
      unfold profileOverlap
      split
      · exact le_rfl
      · unfold profileWeight tipWeight
        positivity
    _ = anchorWeight n k a t u v *
          (∑ ell ∈ Finset.range m, tipWeight (tipRate n k a t) ell) := by
      unfold profileWeight
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_tipWeight_le_exp hr m) hB

private theorem anchorless_rate_vs_bound {n k a : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (ha : 1 ≤ a) :
    tipRate n k a 0 ≤ a^4 * k^4 / n := by
  have hn' : 0 ≤ n := by linarith
  have ha1 : 1 ≤ a^4 := by
    have h : a^1 ≤ a^4 := pow_le_pow_right₀ ha (by omega)
    exact ha.trans (by simpa using h)
  have hk2 : k^2 ≤ k^4 := pow_le_pow_right₀ hk (by omega)
  unfold tipRate
  rw [pow_zero, mul_one]
  exact div_le_div_of_nonneg_right
    (hk2.trans (le_mul_of_one_le_left (by positivity) ha1)) hn'

/-- The entire common-tip series for each role profile with disjoint
anchors. The case u=v=0 only starts at positive common-tip order. -/
theorem disjoint_anchor_profile_sum {n k a : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (ha : 1 ≤ a) (hSparse : a*k^2 ≤ Real.sqrt n)
    {u v : ℕ} (hu : u ≤ 2) (hv : v ≤ 2) (m : ℕ) :
    (∑ ell ∈ Finset.range (m+1), profileOverlap n k a 0 u v ell) ≤
      (a^4*k^4/n) * Real.exp 1 := by
  have hb := basic_size_bounds hn hk ha hSparse
  have hn0 : 0 ≤ n := by linarith
  have hk0 : 0 ≤ k := by linarith
  have ha0 : 0 ≤ a := by linarith
  by_cases hc : 0 < u+v
  · exact (profile_sum_at_most hn0 hk0 ha0 hb.2.1 u v (m+1)).trans
      (mul_le_mul (disjoint_anchor_weight_bound hn hk ha hu hv hc)
        (Real.exp_le_exp.mpr hb.2.2.1) (Real.exp_nonneg _)
        (div_nonneg (by positivity) hn0))
  · have hu0 : u = 0 := by omega
    have hv0 : v = 0 := by omega
    subst u
    subst v
    simp only [profileOverlap, profileWeight, anchorWeight, Nat.add_zero, Nat.zero_add,
      Nat.zero_mul, pow_zero, mul_one, div_one, one_mul]
    exact (sum_positive_tipWeight_le hb.2.1 m).trans
      (mul_le_mul (anchorless_rate_vs_bound hn hk ha)
        (Real.exp_le_exp.mpr hb.2.2.1) (Real.exp_nonneg _)
        (div_nonneg (by positivity) hn0))

/-- The entire common-tip series for a role profile with one shared anchor. -/
theorem shared_anchor_profile_sum {n k a : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (ha : 1 ≤ a) (hSparse : a*k^2 ≤ Real.sqrt n)
    {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) (m : ℕ) :
    (∑ ell ∈ Finset.range (m+1), profileOverlap n k a 1 u v ell) ≤
      (1/n) * Real.exp 1 := by
  have hb := basic_size_bounds hn hk ha hSparse
  have hn0 : 0 ≤ n := by linarith
  have hk0 : 0 ≤ k := by linarith
  have ha0 : 0 ≤ a := by linarith
  exact (profile_sum_at_most hn0 hk0 ha0 hb.2.2.2.1 u v (m+1)).trans
    (mul_le_mul (shared_anchor_weight_bound hn hk ha hSparse hu hv)
      (Real.exp_le_exp.mpr hb.2.2.2.2) (Real.exp_nonneg _) (by positivity))

/-- Aggregate all profiles with t=0 or t=1. The estimate is uniform in the
tip-order cutoff m and keeps the better O(1/n) term for a shared anchor. -/
theorem distinct_anchor_aggregate_split {n k a : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (ha : 1 ≤ a) (hSparse : a*k^2 ≤ Real.sqrt n)
    (m : ℕ) :
    (∑ u ∈ Finset.range 3, ∑ v ∈ Finset.range 3, ∑ ell ∈ Finset.range (m+1),
        profileOverlap n k a 0 u v ell) +
    (∑ u ∈ Finset.range 2, ∑ v ∈ Finset.range 2, ∑ ell ∈ Finset.range (m+1),
        profileOverlap n k a 1 u v ell) ≤
      9 * (a^4*k^4/n) * Real.exp 1 + 4 * (1/n) * Real.exp 1 := by
  have hZero :
      (∑ u ∈ Finset.range 3, ∑ v ∈ Finset.range 3, ∑ ell ∈ Finset.range (m+1),
        profileOverlap n k a 0 u v ell) ≤ 9 * (a^4*k^4/n) * Real.exp 1 := by
    calc
      _ ≤ ∑ u ∈ Finset.range 3, ∑ v ∈ Finset.range 3, (a^4*k^4/n) * Real.exp 1 := by
        apply Finset.sum_le_sum
        intro u hu
        apply Finset.sum_le_sum
        intro v hv
        exact disjoint_anchor_profile_sum hn hk ha hSparse
          (by have := Finset.mem_range.mp hu; omega)
          (by have := Finset.mem_range.mp hv; omega) m
      _ = _ := by simp; ring
  have hOne :
      (∑ u ∈ Finset.range 2, ∑ v ∈ Finset.range 2, ∑ ell ∈ Finset.range (m+1),
        profileOverlap n k a 1 u v ell) ≤ 4 * (1/n) * Real.exp 1 := by
    calc
      _ ≤ ∑ u ∈ Finset.range 2, ∑ v ∈ Finset.range 2, (1/n) * Real.exp 1 := by
        apply Finset.sum_le_sum
        intro u hu
        apply Finset.sum_le_sum
        intro v hv
        exact shared_anchor_profile_sum hn hk ha hSparse
          (by have := Finset.mem_range.mp hu; omega)
          (by have := Finset.mem_range.mp hv; omega) m
      _ = _ := by simp; ring
  exact add_le_add hZero hOne

/-- This is the O(k^4/n) factor in the second-moment budget. The parameter a
is a fixed upper bound on 1/(p sqrt n). -/
theorem distinct_anchor_aggregate {n k a : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (ha : 1 ≤ a) (hSparse : a*k^2 ≤ Real.sqrt n)
    (m : ℕ) :
    (∑ u ∈ Finset.range 3, ∑ v ∈ Finset.range 3, ∑ ell ∈ Finset.range (m+1),
        profileOverlap n k a 0 u v ell) +
    (∑ u ∈ Finset.range 2, ∑ v ∈ Finset.range 2, ∑ ell ∈ Finset.range (m+1),
        profileOverlap n k a 1 u v ell) ≤
      13 * a^4 * Real.exp 1 * k^4/n := by
  refine (distinct_anchor_aggregate_split hn hk ha hSparse m).trans ?_
  have hAK : 1 ≤ a^4*k^4 := by
    have hA : a^1 ≤ a^4 := pow_le_pow_right₀ ha (by omega)
    have hK : k^1 ≤ k^4 := pow_le_pow_right₀ hk (by omega)
    have hB : 1 ≤ a^4 := ha.trans (by simpa using hA)
    have hC : 1 ≤ k^4 := hk.trans (by simpa using hK)
    simpa using (mul_le_mul hB hC (by norm_num : (0 : ℝ) ≤ 1) (by positivity))
  have hn' : 0 < n := by linarith
  have hR := div_le_div_of_nonneg_right hAK hn'.le
  calc
    _ ≤ 9 * (a^4*k^4/n)*Real.exp 1 + 4 * (a^4*k^4/n)*Real.exp 1 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num : 0 ≤ (4 : ℝ)))
        (Real.exp_nonneg 1))
    _ = _ := by ring

end

end JSP960.CodegreeDistinctOverlap

namespace JSP960.CodegreeDistinctOverlap

open scoped BigOperators

/-- A finite universe's k-sets with exactly t and v sites in two marked
classes. For disjoint classes this includes the anchor choices as well as
the candidate tip choices. -/
def roleSets {V : Type} [DecidableEq V] (U A S : Finset V) (k t v : ℕ) : Finset (Finset V) :=
  (U.powersetCard k).filter (fun B => (B ∩ A).card = t ∧ (B ∩ S).card = v)

private theorem reconstruct_roleSet {V : Type} [DecidableEq V] (A S B : Finset V) :
    (B ∩ A) ∪ (B ∩ S) ∪ (B \ (A ∪ S)) = B := by
  ext x
  by_cases ha : x ∈ A <;> by_cases hs : x ∈ S <;>
    simp [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, ha, hs]

/-- The exact three-bin combinatorial majorant before asymptotics. The
residual bin is the complement of both marked classes. -/
theorem roleSets_card_le {V : Type} [DecidableEq V] (U A S : Finset V)
    (hAS : Disjoint A S) (k t v : ℕ) :
    (roleSets U A S k t v).card ≤
      A.card.choose t * S.card.choose v * (U \ (A ∪ S)).card.choose (k-t-v) := by
  let target := (A.powersetCard t ×ˢ S.powersetCard v) ×ˢ
    (U \ (A ∪ S)).powersetCard (k-t-v)
  let f : Finset V → (Finset V × Finset V) × Finset V :=
    fun B => ((B ∩ A, B ∩ S), B \ (A ∪ S))
  have hF : ∀ B ∈ roleSets U A S k t v, f B ∈ target := by
    intro B hB
    obtain ⟨hB0, hCardA, hCardS⟩ := Finset.mem_filter.mp hB
    obtain ⟨hBU, hBcard⟩ := Finset.mem_powersetCard.mp hB0
    have hDisj : Disjoint (B ∩ A) (B ∩ S) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (Finset.disjoint_left.mp hAS) (Finset.mem_inter.mp hx).2
        (Finset.mem_inter.mp hy).2
    have hRemainder : (B \ (A ∪ S)).card = k-t-v := by
      have h := Finset.card_sdiff_add_card_inter B (A ∪ S)
      rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hDisj,
        hCardA, hCardS, hBcard] at h
      omega
    have hRsub : B \ (A ∪ S) ⊆ U \ (A ∪ S) := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hBU (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hCardA⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hCardS⟩⟩,
      Finset.mem_powersetCard.mpr ⟨hRsub, hRemainder⟩⟩
  have hInj : Set.InjOn f (roleSets U A S k t v : Set (Finset V)) := by
    intro B _ C _ h
    have he := congrArg (fun z : (Finset V × Finset V) × Finset V =>
      z.1.1 ∪ z.1.2 ∪ z.2) h
    change (B ∩ A) ∪ (B ∩ S) ∪ (B \ (A ∪ S)) =
      (C ∩ A) ∪ (C ∩ S) ∪ (C \ (A ∪ S)) at he
    rwa [reconstruct_roleSet, reconstruct_roleSet] at he
  have h := Finset.card_le_card_of_injOn f hF hInj
  simpa [target, Finset.card_product, Finset.card_powersetCard] using h

end JSP960.CodegreeDistinctOverlap

namespace JSP960.CodegreeDistinctOverlap

noncomputable section

private theorem choose_cast_le_pow_div {N m : ℕ} :
    (N.choose m : ℝ) ≤ (N : ℝ)^m / m.factorial := by
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  apply (le_div_iff₀ hm).2
  exact_mod_cast (show N.choose m * m.factorial ≤ N^m by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N m)

/-- The normalized anchor-pair class, with t common anchors and v old tips
used as new anchors, is bounded by 16 k^v/n^(t+v). -/
theorem anchor_choice_ratio_bound {n k t v : ℕ} (hn : 2 ≤ n) (htv : t+v ≤ 2) :
    ((2 : ℕ).choose t : ℝ) * (k.choose v : ℝ) *
        ((n-k-2).choose (2-t-v) : ℝ) / (n.choose 2 : ℝ)
      ≤ 16 * (k : ℝ)^v / (n : ℝ)^(t+v) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hChoose : (n : ℝ)^2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith [mul_nonneg hn'.le (sub_nonneg.mpr hn2)]
  have hPos : (0 : ℝ) < (n : ℝ)^2 / 4 := by positivity
  have hFirst : (((2 : ℕ).choose t : ℕ) : ℝ) ≤ 4 := by
    exact_mod_cast (show (2 : ℕ).choose t ≤ 4 from
      (Nat.choose_le_pow 2 t).trans (pow_le_pow_right₀ (by norm_num) (show t ≤ 2 by omega)))
  have hSecond : (k.choose v : ℝ) ≤ (k : ℝ)^v := by exact_mod_cast Nat.choose_le_pow k v
  have hThird : ((n-k-2).choose (2-t-v) : ℝ) ≤ (n : ℝ)^(2-t-v) := by
    exact_mod_cast
      ((Nat.choose_le_pow (n-k-2) (2-t-v)).trans
        (Nat.pow_le_pow_left (show n-k-2 ≤ n by omega) _))
  have hExp : 2 = (2-t-v)+(t+v) := by omega
  calc
    _ ≤ (4*(k : ℝ)^v*(n : ℝ)^(2-t-v)) / ((n : ℝ)^2/4) := by
      apply (div_le_div_of_nonneg_right _ (hPos.le.trans hChoose)).trans
        (div_le_div_of_nonneg_left (by positivity) hPos hChoose)
      gcongr
    _ = _ := by
      have he : (n : ℝ)^2 = (n : ℝ)^(2-t-v)*(n : ℝ)^(t+v) := by
        conv_lhs => rw [hExp]
        rw [pow_add]
      rw [he]
      have hne1 := (pow_pos hn' (2-t-v)).ne'
      have hne2 := (pow_pos hn' (t+v)).ne'
      field_simp [hne1, hne2]; ring

/-- Hypergeometric inclusion of m fixed labels, expressed as a ratio of
binomials and bounded by its elementary descending-factorial estimate. -/
theorem choose_inclusion_ratio_bound {N k m : ℕ} (hk : k ≤ N) (hm : m ≤ k) :
    ((N-m).choose (k-m) : ℝ) / (N.choose k : ℝ) ≤
      (k : ℝ)^m / ((N+1-m : ℕ) : ℝ)^m := by
  have hmN : m ≤ N := hm.trans hk
  have hChooseN : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
  have hChooseS : (0 : ℝ) < N.choose m := by exact_mod_cast Nat.choose_pos hmN
  have hFact : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hBase : (0 : ℝ) < ((N+1-m : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < N+1-m by omega)
  have hId : (N.choose k : ℝ) * (k.choose m : ℝ) =
      (N.choose m : ℝ) * ((N-m).choose (k-m) : ℝ) := by exact_mod_cast Nat.choose_mul hm
  have hNEd : (N.descFactorial m : ℝ) =
      (m.factorial : ℝ) * (N.choose m : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N m
  have hKEd : (k.descFactorial m : ℝ) =
      (m.factorial : ℝ) * (k.choose m : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k m
  have hRatio : ((N-m).choose (k-m) : ℝ) / (N.choose k : ℝ) =
      (k.descFactorial m : ℝ) / (N.descFactorial m : ℝ) := by
    rw [hNEd, hKEd, mul_div_mul_left _ _ hFact.ne']
    apply (div_eq_div_iff hChooseN.ne' hChooseS.ne').2
    linear_combination -hId
  rw [hRatio]
  have hLo : (((N+1-m : ℕ) : ℝ)^m) ≤ (N.descFactorial m : ℝ) :=
    by exact_mod_cast Nat.pow_sub_le_descFactorial N m
  have hUp : (k.descFactorial m : ℝ) ≤ (k : ℝ)^m :=
    by exact_mod_cast Nat.descFactorial_le_pow k m
  have hPow : (0 : ℝ) < (((N+1-m : ℕ) : ℝ)^m) := pow_pos hBase m
  exact (div_le_div_of_nonneg_right hUp (hPow.le.trans hLo)).trans
    (div_le_div_of_nonneg_left (by positivity) hPow hLo)

/-- Conditional on the new anchor pair, the overlap restrictions on its
tip set can be upper-counted by requiring only the chosen u and ell labels.
The two binomial coefficients count the possible required labels. -/
theorem tip_choice_ratio_bound {n k t v u ell : ℕ}
    (hn : 2*(k+1) ≤ n) (hu : u ≤ 2) (hm : u+ell ≤ k) :
    ((2-t).choose u : ℝ) * ((k-v).choose ell : ℝ) *
      (((n-2)-(u+ell)).choose (k-(u+ell)) : ℝ) / ((n-2).choose k : ℝ) ≤
      4 * ((k : ℝ)^ell / ell.factorial) * (2*(k : ℝ)/n)^(u+ell) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkN : k ≤ n-2 := by omega
  have hBin : (0 : ℝ) < (n-2).choose k := by exact_mod_cast Nat.choose_pos hkN
  have hSmall : (n : ℝ)/2 ≤ (((n-2)+1-(u+ell) : ℕ) : ℝ) := by
    have hN : n ≥ 2 := by omega
    have hNU : u+ell ≤ n-2+1 := by omega
    have hT : (2 : ℝ)*((k : ℝ)+1) ≤ n := by exact_mod_cast hn
    have hT2 : ((u+ell : ℕ) : ℝ) ≤ k := by exact_mod_cast hm
    rw [Nat.cast_sub hNU, Nat.cast_add, Nat.cast_sub hN]
    norm_num
    push_cast at hT2
    linarith
  have hr : ((n : ℝ)/2)^((u+ell : ℕ)) ≤ (((((n-2)+1-(u+ell)) : ℕ) : ℝ))^(u+ell) :=
    pow_le_pow_left₀ (by positivity) hSmall _
  have hPos : (0 : ℝ) < ((n : ℝ)/2)^(u+ell) := by positivity
  have hFrac := (choose_inclusion_ratio_bound hkN hm).trans
    (div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg k) _) hPos hr)
  have hFirst : ((2-t).choose u : ℝ) ≤ 4 := by
    exact_mod_cast (show (2-t).choose u ≤ 4 from
      (Nat.choose_le_pow (2-t) u).trans
        ((Nat.pow_le_pow_left (Nat.sub_le 2 t) u).trans
          (pow_le_pow_right₀ (by norm_num) hu)))
  have hSecond : ((k-v).choose ell : ℝ) ≤ (k : ℝ)^ell / ell.factorial :=
    (choose_cast_le_pow_div (N := k-v) (m := ell)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le k v) _)
        (by positivity))
  have hFact : (((n-2)-(u+ell)).choose (k-(u+ell)) : ℝ) / ((n-2).choose k : ℝ)
      ≤ (2*(k : ℝ)/n)^(u+ell) := by
    rw [div_pow]
    convert hFrac using 1
    rw [div_pow]
    have hne : ((n : ℝ)^(u+ell)) ≠ 0 := (pow_pos hn' _).ne'
    field_simp [hne]; ring
  rw [mul_div_assoc]
  apply mul_le_mul _ hFact (by positivity) (by positivity)
  exact mul_le_mul hFirst hSecond (by positivity) (by norm_num)

end

end JSP960.CodegreeDistinctOverlap

namespace JSP960.CodegreeDistinctOverlap

noncomputable section

/-- Product of the anchor and tip majorants, with q the inverse edge
probability. This is computed without reference to survival correlations. -/
def binomialProfile (n k : ℕ) (q : ℝ) (t u v ell : ℕ) : ℝ :=
  ((((2 : ℕ).choose t : ℝ) * (k.choose v : ℝ) *
        ((n-k-2).choose (2-t-v) : ℝ)) / (n.choose 2 : ℝ)) *
  ((((2-t).choose u : ℝ) * ((k-v).choose ell : ℝ) *
        (((n-2)-(u+ell)).choose (k-(u+ell)) : ℝ)) / ((n-2).choose k : ℝ)) *
  q^(t*ell+u*v)

/-- Full pointwise bridge to the normalized profile weight, with the
harmless replacement k by 2k paying the finite universe denominators. -/
theorem binomialProfile_le_majorant {n k t u v ell : ℕ} {q a : ℝ}
    (hn : 2*(k+1) ≤ n) (htv : t+v ≤ 2) (hu : u ≤ 2) (hm : u+ell ≤ k)
    (hq : 0 ≤ q) (hqa : q ≤ a * Real.sqrt n) :
    binomialProfile n k q t u v ell ≤
      64 * profileWeight n (2*k) a t u v ell := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hk2 : (k : ℝ) ≤ 2*k := by linarith
  have hAnchor := (anchor_choice_ratio_bound (show 2 ≤ n by omega) htv).trans
    (show 16 * (k : ℝ)^v / (n : ℝ)^(t+v) ≤
          16 * (2*(k : ℝ))^v / (n : ℝ)^(t+v) by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0 hk2 _) (by norm_num)) (by positivity))
  have hTip := (tip_choice_ratio_bound (t := t) (v := v) hn hu hm).trans
    (show 4 * ((k : ℝ)^ell / ell.factorial) * (2*(k : ℝ)/n)^(u+ell) ≤
          4 * ((2*(k : ℝ))^ell / ell.factorial) * (2*(k : ℝ)/n)^(u+ell) by
      gcongr)
  have hQ := pow_le_pow_left₀ hq hqa (t*ell+u*v)
  unfold binomialProfile
  calc
    _ ≤ (16 * (2*(k : ℝ))^v / (n : ℝ)^(t+v)) *
          (4 * ((2*(k : ℝ))^ell / ell.factorial) * (2*(k : ℝ)/n)^(u+ell)) *
             (a*Real.sqrt n)^(t*ell+u*v) := by
          have hM := mul_le_mul hAnchor hTip (by positivity) (by positivity)
          exact mul_le_mul hM hQ (by positivity) (by positivity)
    _ = 64 * profileWeight n (2*k) a t u v ell := by
      unfold profileWeight anchorWeight tipWeight tipRate
      simp only [pow_add, div_pow, pow_two, mul_pow, pow_mul]
      have hNE (j : ℕ) : (n : ℝ)^j ≠ 0 := (pow_pos hn' _).ne'
      have hE : (ell.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero ell
      field_simp [hNE, hE]; ring

/-- Only feasible classes with at least one shared vertex are used. -/
def feasibleBinomialOverlap (n k : ℕ) (q : ℝ) (t u v ell : ℕ) : ℝ :=
  if 0 < t+u+v+ell ∧ t+v ≤ 2 ∧ u+ell ≤ k then binomialProfile n k q t u v ell else 0

/-- The summed finite binomial majorants enter the remainder as k^4/n,
with no dependence on the number of possible common tips. This statement
has no process-specific probability assumptions. -/
theorem distinct_anchor_binomial_aggregate {n k : ℕ} {q a : ℝ}
    (hn : 2*(k+1) ≤ n) (hk : 1 ≤ k) (ha : 1 ≤ a)
    (hSparse : a*(2*(k : ℝ))^2 ≤ Real.sqrt n)
    (hq : 0 ≤ q) (hqa : q ≤ a * Real.sqrt n) (m : ℕ) :
    (∑ u ∈ Finset.range 3, ∑ v ∈ Finset.range 3, ∑ ell ∈ Finset.range (m+1),
        feasibleBinomialOverlap n k q 0 u v ell) +
    (∑ u ∈ Finset.range 2, ∑ v ∈ Finset.range 2, ∑ ell ∈ Finset.range (m+1),
        feasibleBinomialOverlap n k q 1 u v ell) ≤
      13312 * a^4 * Real.exp 1 * (k : ℝ)^4/n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hk1 : (1 : ℝ) ≤ 2*(k : ℝ) := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have ha0 : 0 ≤ a := by linarith
  have hPoint (t u v ell : ℕ) (hu : u ≤ 2) :
      feasibleBinomialOverlap n k q t u v ell ≤
        64 * profileOverlap n (2*k) a t u v ell := by
    unfold feasibleBinomialOverlap
    split
    · rename_i h
      rw [profileOverlap, ite_eq_left h.1]
      exact binomialProfile_le_majorant hn h.2.1 hu h.2.2 hq hqa
    · unfold profileOverlap
      split
      · unfold profileWeight anchorWeight tipWeight tipRate
        positivity
      · norm_num
  have hb (r t : ℕ) (hr : r ≤ 3) :
      (∑ u ∈ Finset.range r, ∑ v ∈ Finset.range r, ∑ ell ∈ Finset.range (m+1),
          feasibleBinomialOverlap n k q t u v ell) ≤
      64 * (∑ u ∈ Finset.range r, ∑ v ∈ Finset.range r, ∑ ell ∈ Finset.range (m+1),
          profileOverlap n (2*k) a t u v ell) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu =>
      Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun ell _ => ?_
    have hu' := Finset.mem_range.mp hu
    exact hPoint t u v ell (by omega)
  calc
    _ ≤ 64 * (∑ u ∈ Finset.range 3, ∑ v ∈ Finset.range 3, ∑ ell ∈ Finset.range (m+1),
        profileOverlap n (2*k) a 0 u v ell) +
      64 * (∑ u ∈ Finset.range 2, ∑ v ∈ Finset.range 2, ∑ ell ∈ Finset.range (m+1),
        profileOverlap n (2*k) a 1 u v ell) := add_le_add (hb 3 0 (by norm_num)) (hb 2 1 (by norm_num))
    _ = 64 * ((∑ u ∈ Finset.range 3, ∑ v ∈ Finset.range 3, ∑ ell ∈ Finset.range (m+1),
        profileOverlap n (2*k) a 0 u v ell) +
      (∑ u ∈ Finset.range 2, ∑ v ∈ Finset.range 2, ∑ ell ∈ Finset.range (m+1),
        profileOverlap n (2*k) a 1 u v ell)) := by rw [mul_add]
    _ ≤ 64 * (13 * a^4 * Real.exp 1 * (2*(k : ℝ))^4/n) :=
      mul_le_mul_of_nonneg_left (distinct_anchor_aggregate hn1 hk1 ha hSparse m) (by norm_num)
    _ = _ := by ring

end

end JSP960.CodegreeDistinctOverlap

namespace JSP960.CodegreeDistinctOverlap

open scoped BigOperators

/-- A second formal book with the designated overlap profile relative to
the fixed first anchor pair A and tip set S. The sigma first coordinate
is its anchor pair, and the second one is a tip set disjoint from it. -/
def countedBookProfile {V : Type} [DecidableEq V] (U A S : Finset V)
    (k t u v ell : ℕ) : Finset (Sigma (fun _ : Finset V => Finset V)) :=
  (roleSets U A S 2 t v).sigma (fun B =>
    roleSets (U \ B) (A \ B) (S \ B) k u ell)

/-- The actual cardinality for one distinct/identical anchor category
is bounded by the product of the anchor binomial count and tip binomial
count. The use of N-(u+ell) in the last factor relaxes away the prohibitions
on *additional* role hits, rather than treating them as independent. -/
theorem countedBookProfile_card_le {V : Type} [DecidableEq V] (U A S : Finset V)
    (hAU : A ⊆ U) (hSU : S ⊆ U) (hAS : Disjoint A S)
    (hA : A.card = 2) (hS : S.card = k)
    (hu : u ≤ 2-t) (hell : ell ≤ k-v) :
    (countedBookProfile U A S k t u v ell).card ≤
      ((2 : ℕ).choose t * k.choose v * (U.card-k-2).choose (2-t-v)) *
        ((2-t).choose u * (k-v).choose ell *
           ((U.card-2)-(u+ell)).choose (k-(u+ell))) := by
  have hComp : (U \ (A ∪ S)).card = U.card-k-2 := by
    have h := Finset.card_sdiff_add_card_inter U (A ∪ S)
    rw [Finset.inter_eq_right.mpr (Finset.union_subset hAU hSU),
        Finset.card_union_of_disjoint hAS, hA, hS] at h
    omega
  have hAnchor : (roleSets U A S 2 t v).card ≤
      (2 : ℕ).choose t * k.choose v * (U.card-k-2).choose (2-t-v) := by
    simpa [hA, hS, hComp] using roleSets_card_le U A S hAS 2 t v
  have hTips : ∀ B ∈ roleSets U A S 2 t v,
      (roleSets (U \ B) (A \ B) (S \ B) k u ell).card ≤
        (2-t).choose u * (k-v).choose ell *
          ((U.card-2)-(u+ell)).choose (k-(u+ell)) := by
    intro B hB
    obtain ⟨hBU, hbA, hbS⟩ := Finset.mem_filter.mp hB
    obtain ⟨hBU', hB2⟩ := Finset.mem_powersetCard.mp hBU
    have hN : (U \ B).card = U.card-2 := by
      have h := Finset.card_sdiff_add_card_inter U B
      rw [Finset.inter_eq_right.mpr hBU', hB2] at h
      omega
    have hA' : (A \ B).card = 2-t := by
      have h := Finset.card_sdiff_add_card_inter A B
      rw [Finset.inter_comm, hbA, hA] at h
      omega
    have hS' : (S \ B).card = k-v := by
      have h := Finset.card_sdiff_add_card_inter S B
      rw [Finset.inter_comm, hbS, hS] at h
      omega
    have hDisj : Disjoint (A \ B) (S \ B) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact Finset.disjoint_left.mp hAS (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
    have hSub : (A \ B) ∪ (S \ B) ⊆ U \ B :=
      Finset.union_subset (Finset.sdiff_subset_sdiff hAU (Finset.Subset.refl B))
        (Finset.sdiff_subset_sdiff hSU (Finset.Subset.refl B))
    have hLast : ((U \ B) \ ((A \ B) ∪ (S \ B))).card ≤ (U.card-2)-(u+ell) := by
      have h := Finset.card_sdiff_add_card_inter (U \ B) ((A \ B) ∪ (S \ B))
      rw [Finset.inter_eq_right.mpr hSub, Finset.card_union_of_disjoint hDisj,
          hN, hA', hS'] at h
      omega
    have hR := roleSets_card_le (U \ B) (A \ B) (S \ B) hDisj k u ell
    rw [hA', hS', show k-u-ell = k-(u+ell) by omega] at hR
    exact hR.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hLast))
  unfold countedBookProfile
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ B ∈ roleSets U A S 2 t v, (2-t).choose u * (k-v).choose ell *
          ((U.card-2)-(u+ell)).choose (k-(u+ell)) := Finset.sum_le_sum hTips
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ hAnchor

end JSP960.CodegreeDistinctOverlap

namespace JSP960.CodegreeDistinctOverlap

open scoped BigOperators

noncomputable section

/-- A nonempty class cannot violate the four feasibility restrictions.
The remaining restriction (at least one shared vertex) is deliberate. -/
theorem countedBookProfile_feasible {V : Type} [DecidableEq V]
    (U A S : Finset V) (hAS : Disjoint A S) (hA : A.card = 2) (hS : S.card = k)
    {w : Sigma (fun _ : Finset V => Finset V)}
    (hw : w ∈ countedBookProfile U A S k t u v ell) :
    t+v ≤ 2 ∧ u+ell ≤ k ∧ u ≤ 2-t ∧ ell ≤ k-v := by
  obtain ⟨ha, hs⟩ := Finset.mem_sigma.mp hw
  obtain ⟨ha0, hA', hS'⟩ := Finset.mem_filter.mp ha
  obtain ⟨hs0, hu', he'⟩ := Finset.mem_filter.mp hs
  obtain ⟨_, ha2⟩ := Finset.mem_powersetCard.mp ha0
  obtain ⟨_, hsk⟩ := Finset.mem_powersetCard.mp hs0
  have hd (Z A' S' : Finset V) (h : Disjoint A' S') :
      Disjoint (Z ∩ A') (Z ∩ S') := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact Finset.disjoint_left.mp h (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
  have haUnion := Finset.card_union_of_disjoint (hd w.fst A S hAS)
  rw [hA', hS'] at haUnion
  have haSub : (w.fst ∩ A) ∪ (w.fst ∩ S) ⊆ w.fst :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have haBound := Finset.card_le_card haSub
  rw [haUnion, ha2] at haBound
  have hSep : Disjoint (A \ w.fst) (S \ w.fst) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact Finset.disjoint_left.mp hAS (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
  have htUnion := Finset.card_union_of_disjoint (hd w.snd _ _ hSep)
  rw [hu', he'] at htUnion
  have htSub : (w.snd ∩ (A \ w.fst)) ∪ (w.snd ∩ (S \ w.fst)) ⊆ w.snd :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have htBound := Finset.card_le_card htSub
  rw [htUnion, hsk] at htBound
  have huBound := Finset.card_le_card
    (show w.snd ∩ (A \ w.fst) ⊆ A \ w.fst from Finset.inter_subset_right)
  have heBound := Finset.card_le_card
    (show w.snd ∩ (S \ w.fst) ⊆ S \ w.fst from Finset.inter_subset_right)
  rw [hu'] at huBound
  rw [he'] at heBound
  have hLeft := Finset.card_sdiff_add_card_inter A w.fst
  have hRight := Finset.card_sdiff_add_card_inter S w.fst
  rw [Finset.inter_comm, hA', hA] at hLeft
  rw [Finset.inter_comm, hS', hS] at hRight
  exact ⟨haBound, htBound, by omega, by omega⟩

/-- Normalize the actual count of second books in the profile by the
number of all second books. The weight q is the inverse edge density.
The fully vertex-disjoint pair is omitted, but no other nonempty class
is removed if it shares a vertex. -/
def countedOverlapWeight {V : Type} [DecidableEq V] (U A S : Finset V)
    (k : ℕ) (q : ℝ) (t u v ell : ℕ) : ℝ :=
  if 0 < t+u+v+ell then
    ((countedBookProfile U A S k t u v ell).card : ℝ) /
      ((U.card.choose 2 : ℝ) * ((U.card-2).choose k : ℝ)) *
       q^(t*ell+u*v)
  else 0

theorem countedOverlapWeight_le_binomial {V : Type} [DecidableEq V] (U A S : Finset V)
    (hAU : A ⊆ U) (hSU : S ⊆ U) (hAS : Disjoint A S)
    (hA : A.card = 2) (hS : S.card = k)
    (q : ℝ) (hq : 0 ≤ q) (t u v ell : ℕ) :
    countedOverlapWeight U A S k q t u v ell ≤
      feasibleBinomialOverlap U.card k q t u v ell := by
  by_cases hOverlap : 0 < t+u+v+ell
  · by_cases hNonempty : (countedBookProfile U A S k t u v ell).Nonempty
    · obtain ⟨w, hw⟩ := hNonempty
      obtain ⟨ha, hb, hc, hd⟩ := countedBookProfile_feasible U A S hAS hA hS hw
      rw [countedOverlapWeight, ite_eq_left hOverlap, feasibleBinomialOverlap,
          ite_eq_left ⟨hOverlap, ha, hb⟩, binomialProfile]
      have h := countedBookProfile_card_le U A S hAU hSU hAS hA hS hc hd
      have hR : ((countedBookProfile U A S k t u v ell).card : ℝ) ≤
        (((2 : ℕ).choose t : ℝ) * (k.choose v : ℝ) *
          ((U.card-k-2).choose (2-t-v) : ℝ)) *
        (((2-t).choose u : ℝ) * ((k-v).choose ell : ℝ) *
          (((U.card-2)-(u+ell)).choose (k-(u+ell)) : ℝ)) := by exact_mod_cast h
      rw [div_mul_div_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hR (by positivity)) (by positivity)
    · have he : countedBookProfile U A S k t u v ell = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hNonempty
      simp only [countedOverlapWeight, he, Finset.card_empty, Nat.cast_zero, zero_div,
        zero_mul, ite_eq_left hOverlap]
      unfold feasibleBinomialOverlap
      split
      · unfold binomialProfile
        positivity
      · exact le_rfl
  · simp [countedOverlapWeight, feasibleBinomialOverlap, hOverlap]

/-- Actual finite grouped overlap budget for books on a specified universe.
Each summand is a normalized cardinality of the overlap class, reweighted
by the exact shared-edge exponent t*ell+u*v. -/
theorem distinct_anchor_counted_aggregate {V : Type} [DecidableEq V] (U A S : Finset V)
    (hAU : A ⊆ U) (hSU : S ⊆ U) (hAS : Disjoint A S)
    (hA : A.card = 2) (hS : S.card = k)
    (hn : 2*(k+1) ≤ U.card) (hk : 1 ≤ k)
    {q a : ℝ} (ha : 1 ≤ a) (hSparse : a*(2*(k : ℝ))^2 ≤ Real.sqrt U.card)
    (hq : 0 ≤ q) (hqa : q ≤ a * Real.sqrt U.card) (m : ℕ) :
    (∑ u ∈ Finset.range 3, ∑ v ∈ Finset.range 3, ∑ ell ∈ Finset.range (m+1),
        countedOverlapWeight U A S k q 0 u v ell) +
    (∑ u ∈ Finset.range 2, ∑ v ∈ Finset.range 2, ∑ ell ∈ Finset.range (m+1),
        countedOverlapWeight U A S k q 1 u v ell) ≤
      13312 * a^4 * Real.exp 1 * (k : ℝ)^4/U.card := by
  refine le_trans (add_le_add ?_ ?_) (distinct_anchor_binomial_aggregate hn hk ha hSparse hq hqa m)
  all_goals
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    apply Finset.sum_le_sum
    intro ell _
    exact countedOverlapWeight_le_binomial U A S hAU hSU hAS hA hS q hq _ u v ell

end

end JSP960.CodegreeDistinctOverlap

namespace JSP960.CodegreeDistinctOverlap

/-- The universe of possible second books before any overlap requirement. -/
def allSecondBooks {V : Type} [DecidableEq V] (U : Finset V)
    (k : ℕ) : Finset (Sigma (fun _ : Finset V => Finset V)) :=
  (U.powersetCard 2).sigma (fun B => (U \ B).powersetCard k)

def overlapCoordinates {V : Type} [DecidableEq V] (A S : Finset V)
    (w : Sigma (fun _ : Finset V => Finset V)) : ℕ × ℕ × ℕ × ℕ :=
  ((w.fst ∩ A).card, (w.snd ∩ (A \ w.fst)).card,
    (w.fst ∩ S).card, (w.snd ∩ (S \ w.fst)).card)

/-- These are genuine disjoint profile fibers, not a count of selected
sub-witnesses that might duplicate the same second book. -/
theorem countedBookProfile_is_fiber {V : Type} [DecidableEq V] (U A S : Finset V)
    (k t u v ell : ℕ) :
    countedBookProfile U A S k t u v ell =
      (allSecondBooks U k).filter (fun w => overlapCoordinates A S w = (t, u, v, ell)) := by
  ext w
  simp only [countedBookProfile, allSecondBooks, roleSets, overlapCoordinates, Finset.mem_sigma,
    Finset.mem_filter, Prod.mk.injEq]
  tauto

/-- Two unordered anchor pairs are different precisely when their
anchor-intersection count is below two. -/
theorem distinct_anchors_iff_shared_lt_two {V : Type} [DecidableEq V] (A B : Finset V)
    (hA : A.card = 2) (hB : B.card = 2) :
    A ≠ B ↔ (A ∩ B).card < 2 := by
  constructor
  · intro h
    have hSub : A ∩ B ⊆ A := Finset.inter_subset_left
    have hC := Finset.card_le_card hSub
    rw [hA] at hC
    by_contra hc
    have hEq : A ∩ B = A := Finset.eq_of_subset_of_card_le hSub (by omega)
    have hAB : A ⊆ B := hEq ▸ Finset.inter_subset_right
    exact h (Finset.eq_of_subset_of_card_le hAB (by omega))
  · rintro h rfl
    simp [hA] at h

end JSP960.CodegreeDistinctOverlap
