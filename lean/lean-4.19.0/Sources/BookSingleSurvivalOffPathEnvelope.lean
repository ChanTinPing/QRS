module

public import BookSingleSurvivalCandidateIntegral
@[expose] public section

/-!
# Pointwise allocation of the path-likelihood factors

Deleting one or two selected factors from a complete local competitor
product costs its denominator, not a second probability estimate. The
only nonconstant bookkeeping costs are the root steps and a non-root
fork. Host-specific cavity calibration supplies the separate bound on
the complete local product and the lower bounds on omitted factors.
-/
namespace JSP960.BookSingleSurvival.OffPathEnvelope
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

def scale (D : ℝ) : ℝ := 1 + 2 * D
def weight (D t : ℝ) : ℝ := (1 + 2 * D * t)⁻¹

theorem scale_pos {D : ℝ} (hD : 0 ≤ D) : 0 < scale D := by
  unfold scale
  linarith

theorem scale_ge_one {D : ℝ} (hD : 0 ≤ D) : 1 ≤ scale D := by
  unfold scale
  linarith

theorem weight_pos {D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) : 0 < weight D t := by
  unfold weight
  apply inv_pos.mpr
  have hh := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hD) ht
  linarith

theorem weight_lower {D t : ℝ} (hD : 0 ≤ D) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (scale D)⁻¹ ≤ weight D t := by
  apply inv_anti₀
  · have hh := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hD) ht.1
    linarith
  · unfold scale
    have hh := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hD)
      (sub_nonneg.mpr ht.2)
    linarith

/-- If each removed probability factor is at least 3/4, dropping at
most two multiplies the remaining product by at most 16/9. The
hypothesis 9/8 on the calibrated full product yields the simple 2b. -/
theorem remove_at_most_two {I : Type*} [DecidableEq I]
    (all chosen : Finset I) (hsub : chosen ⊆ all) (hsize : chosen.card ≤ 2)
    (f : I → ℝ) (hf : ∀ i ∈ all, 0 ≤ f i) (hKeep : ∀ i ∈ chosen, (3:ℝ)/4 ≤ f i)
    {b : ℝ} (hFull : (∏ i ∈ all, f i) ≤ (9:ℝ)/8 * b) :
    (∏ i ∈ all \ chosen, f i) ≤ 2*b := by
  have hL : (3/4:ℝ)^chosen.card ≤ ∏ i ∈ chosen, f i := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) hKeep
  have hL2 : (9/16:ℝ) ≤ ∏ i ∈ chosen, f i := by
    calc
      _ = (3/4:ℝ)^2 := by norm_num
      _ ≤ (3/4:ℝ)^chosen.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hsize
      _ ≤ _ := hL
  have hn : 0 ≤ ∏ i ∈ all \ chosen, f i :=
    Finset.prod_nonneg (fun i hi => hf i (Finset.mem_sdiff.mp hi).1)
  have hMul := mul_le_mul_of_nonneg_left hL2 hn
  rw [Finset.prod_sdiff hsub] at hMul
  linarith

/-- Record the allocation at an individual site. A root can discard
its own entire local factor, at a cost of one scale per selected child.
A non-root binary fork costs one scale, and a non-root single child
costs none. -/
def penalty (root : Bool) (k : Nat) : Nat :=
  if root then k else k - 1

theorem local_allocation {I : Type*} [DecidableEq I] (J : Finset I)
    (points : I → ℝ) (hP : ∀ i ∈ J, points i ∈ Set.Icc (0:ℝ) 1)
    {D w : ℝ} (hD : 0 ≤ D) (root : Bool)
    (hN : J.card ≤ 2)
    (hBound : w ≤ 1)
    (hNonroot : root = false → ∀ i ∈ J,
      (∀ j ∈ J, points j ≤ points i) → w ≤ 2 * weight D (points i)) :
    w ≤ (2:ℝ)^J.card * scale D ^ penalty root J.card * (∏ i ∈ J, weight D (points i)) := by
  have hPos := scale_pos hD
  cases root
  · have hc : J.card = 0 ∨ J.card = 1 ∨ J.card = 2 := by omega
    rcases hc with hc | hc | hc
    · have he := Finset.card_eq_zero.mp hc
      simpa [penalty,he] using hBound
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
      have hh := hNonroot rfl i (by simp) (by simp)
      simpa [penalty] using hh
    · obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
      have hIJ : ({i,j} : Finset I) = J := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert,Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · simp [Finset.card_pair hij,hc]
      rw [← hIJ] at hP hNonroot ⊢
      have hiP := weight_pos hD (hP i (by simp)).1
      have hjP := weight_pos hD (hP j (by simp)).1
      have hiL := weight_lower hD (hP i (by simp))
      have hjL := weight_lower hD (hP j (by simp))
      have hsi : 1 ≤ scale D * weight D (points i) := by
        have hh := mul_le_mul_of_nonneg_left hiL hPos.le
        rw [mul_inv_cancel₀ hPos.ne'] at hh
        exact hh
      have hsj : 1 ≤ scale D * weight D (points j) := by
        have hh := mul_le_mul_of_nonneg_left hjL hPos.le
        rw [mul_inv_cancel₀ hPos.ne'] at hh
        exact hh
      rcases le_total (points i) (points j) with hle | hle
      · have hw := hNonroot rfl j (by simp) (by simp [hle])
        simp only [Finset.card_pair hij,penalty,Bool.false_eq_true,ite_false,
          Nat.reduceSubDiff,pow_one,Finset.prod_pair hij]
        nlinarith [mul_nonneg (sub_nonneg.mpr hsi) hjP.le, hjP.le]
      · have hw := hNonroot rfl i (by simp) (by simp [hle])
        simp only [Finset.card_pair hij,penalty,Bool.false_eq_true,ite_false,
          Nat.reduceSubDiff,pow_one,Finset.prod_pair hij]
        nlinarith [mul_nonneg (sub_nonneg.mpr hsj) hiP.le, hiP.le]
  · have hlocal (i : I) (hi : i ∈ J) : 1 ≤ scale D * weight D (points i) := by
      have hh := mul_le_mul_of_nonneg_left (weight_lower hD (hP i hi)) hPos.le
      rw [mul_inv_cancel₀ hPos.ne'] at hh
      exact hh
    have hprod : 1 ≤ (∏ i ∈ J, scale D * weight D (points i)) := by
      simpa using Finset.prod_le_prod₀ (f:=fun _ => (1:ℝ)) (by intros; norm_num) hlocal
    rw [Finset.prod_mul_distrib,Finset.prod_const] at hprod
    have h2 : 1 ≤ (2:ℝ)^J.card := one_le_pow₀ (by norm_num)
    simp only [penalty, ite_true]
    nlinarith [mul_le_mul_of_nonneg_right h2 (zero_le_one.trans hprod),
      hprod]

/-- Full path allocation. Each retained child has exactly one parent.
The caller separately justifies the cost: at most two root steps
and at most one non-root fork. -/
theorem assemble_allocation {I J : Type*} [DecidableEq J]
    (sites : Finset I) (children : I → Finset J) (root : I → Bool)
    (marked : Finset J) (hs : marked = sites.biUnion children)
    (had : (↑sites : Set I).PairwiseDisjoint children)
    (D : ℝ) (hD : 0 ≤ D) (t : J → ℝ) (ht : ∀ j ∈ marked, 0 ≤ t j) (mass : I → ℝ)
    (hnon : ∀ i ∈ sites, 0 ≤ mass i)
    (hLocal : ∀ i ∈ sites, mass i ≤ (2:ℝ)^(children i).card *
      scale D ^ penalty (root i) (children i).card * (∏ j ∈ children i, weight D (t j)))
    (hCost : (∑ i ∈ sites, penalty (root i) (children i).card) ≤ 3) :
    (∏ i ∈ sites, mass i) ≤
      scale D ^ 3 * (2:ℝ)^marked.card * (∏ j ∈ marked, weight D (t j)) := by
  have hm := Finset.prod_le_prod₀ hnon hLocal
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum,← Finset.prod_biUnion had,← hs,← Finset.card_biUnion had,← hs] at hm
  apply hm.trans
  have hb := pow_le_pow_right₀ (scale_ge_one hD) hCost
  have hw : 0 ≤ ∏ j ∈ marked, weight D (t j) :=
    Finset.prod_nonneg (fun j hj => (weight_pos hD (ht j hj)).le)
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^marked.card) hw)]

/-- A 5% pointwise relative upper error for each of the two individual
cavity probabilities suffices for the complete pair-product bound used
by the deletion estimate. -/
theorem calibrated_pair_le {Q q r : ℝ}
    (hQ : 0 ≤ Q) (hr : 0 ≤ r)
    (h1 : q ≤ (21:ℝ)/20 * Q) (h2 : r ≤ (21:ℝ)/20 * Q) :
    q*r ≤ (9:ℝ)/8 * Q^2 := by
  have hh := mul_le_mul h1 h2 hr (by positivity)
  nlinarith [sq_nonneg Q]

/-- Putting the calibrated full local product and the small omitted
candidate hit masses together gives the actual twofold envelope. -/
theorem calibrated_offpath_le {I : Type*} [DecidableEq I]
    (all chosen : Finset I) (hsub : chosen ⊆ all) (hn : chosen.card ≤ 2)
    (hit : I → ℝ) (hhit : ∀ i ∈ all, hit i ≤ 1)
    (hsmall : ∀ i ∈ chosen, hit i ≤ 1/4)
    {q r D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hr : 0 ≤ r)
    (h1 : q ≤ (21:ℝ)/20 * Real.sqrt (weight D t))
    (h2 : r ≤ (21:ℝ)/20 * Real.sqrt (weight D t))
    (hFull : (∏ i ∈ all, (1 - hit i)) ≤ q*r) :
    (∏ i ∈ all \ chosen, (1-hit i)) ≤ 2 * weight D t := by
  have hW := (weight_pos hD ht).le
  apply remove_at_most_two all chosen hsub hn (fun i => 1 - hit i)
    (fun i hi => sub_nonneg.mpr (hhit i hi)) (fun i hi => by linarith [hsmall i hi])
  have hh := calibrated_pair_le (Real.sqrt_nonneg _) hr h1 h2
  rw [Real.sq_sqrt hW] at hh
  exact hFull.trans hh

end
end JSP960.BookSingleSurvival.OffPathEnvelope
