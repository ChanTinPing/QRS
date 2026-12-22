module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

/-! Reweighting a finite family of comparison laws on the fibers of an observable. -/

open scoped BigOperators Topology

namespace JSP960.FiberMixture

open Filter Finset

noncomputable def fiberMass {Ω I : Type*} [Fintype Ω]
    (observable : Ω → I) (p : Ω → ℝ) (i : I) : ℝ :=
  by
    classical
    exact ∑ x ∈ univ.filter (fun x => observable x = i), p x

noncomputable def overlap {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  ∑ x, min (p x) (q x)

theorem overlap_eq_one_sub_half_l1 {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    overlap p q = 1 - (∑ x, |p x - q x|) / 2 := by
  have h :
      2 * overlap p q = ∑ x, (p x + q x - |p x - q x|) := by
    unfold overlap
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro x _
    by_cases hx : p x ≤ q x
    · rw [min_eq_left hx, abs_of_nonpos (sub_nonpos.mpr hx)]
      linarith
    · have hy := le_of_lt (lt_of_not_ge hx)
      rw [min_eq_right hy, abs_of_nonneg (sub_nonneg.mpr hy)]
      linarith
  rw [sum_sub_distrib, sum_add_distrib, hp, hq] at h
  linarith

/-- If the true edge-count mixture has small overlap, every reweighting has
small overlap as well. The bound is uniform over the new weights. -/
theorem overlap_reweighted_le {Ω I : Type*} [Fintype Ω] [Fintype I]
    (observable : Ω → I) (p c : Ω → ℝ) (w : I → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hc : ∀ x, 0 ≤ c x) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (L : ℝ) (hL : 1 ≤ L) :
    overlap p (fun x => w (observable x) * c x) ≤
      L * overlap p (fun x => fiberMass observable p (observable x) * c x) + 1 / L := by
  classical
  let b := fiberMass observable p
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hb (i : I) : 0 ≤ b i := by
    unfold b fiberMass
    exact sum_nonneg fun x _ => hp x
  have pointwise (x : Ω) :
      min (p x) (w (observable x) * c x) ≤
        L * min (p x) (b (observable x) * c x) +
          if L * b (observable x) < w (observable x) then p x else 0 := by
    split_ifs with hx
    · have hn := mul_nonneg hLpos.le (le_min (hp x) (mul_nonneg (hb (observable x)) (hc x)))
      linarith [min_le_left (p x) (w (observable x) * c x)]
    · rw [add_zero, mul_min_of_nonneg _ _ hLpos.le]
      refine le_min ((min_le_left _ _).trans ?_) ((min_le_right _ _).trans ?_)
      · simpa using mul_le_mul_of_nonneg_right hL (hp x)
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_of_not_gt hx) (hc x)
  have sum_heavy :
      (∑ x, if L * b (observable x) < w (observable x) then p x else 0) =
        ∑ i, if L * b i < w i then b i else 0 := by
    rw [← sum_fiberwise_of_maps_to (s := (univ : Finset Ω)) (t := (univ : Finset I))
      (fun x _ => mem_univ (observable x))]
    refine sum_congr rfl fun i _ => ?_
    calc
      _ = ∑ x ∈ univ.filter (fun x => observable x = i),
          if L * b i < w i then p x else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [(mem_filter.mp hx).2]
      _ = _ := by
        by_cases hi : L * b i < w i
        · simp only [ite_eq_left hi]
          rfl
        · simp [hi]
  calc
    _ ≤ ∑ x, (L * min (p x) (b (observable x) * c x) +
          if L * b (observable x) < w (observable x) then p x else 0) :=
      sum_le_sum fun x _ => pointwise x
    _ = L * overlap p (fun x => b (observable x) * c x) +
        ∑ i, if L * b i < w i then b i else 0 := by
      rw [sum_add_distrib, sum_heavy, overlap, mul_sum]
    _ ≤ L * overlap p (fun x => b (observable x) * c x) + 1 / L := by
      apply add_le_add_right
      calc
        _ ≤ ∑ i, w i / L := by
          refine sum_le_sum fun i _ => ?_
          split_ifs with hi
          · exact (le_div_iff₀ hLpos).2 (by simpa [mul_comm] using hi.le)
          · exact div_nonneg (hw i) hLpos.le
        _ = 1 / L := by rw [← sum_div, hsum]

/-- Matched-observable separation implies separation for arbitrary mixtures of
the same fiber laws. In particular the new weights may vary with n. -/
theorem tendsto_overlap_reweighted {Ω I : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (I n)]
    (observable : ∀ n, Ω n → I n) (p c : ∀ n, Ω n → ℝ) (w : ∀ n, I n → ℝ)
    (hp : ∀ n x, 0 ≤ p n x) (hc : ∀ n x, 0 ≤ c n x)
    (hw : ∀ n i, 0 ≤ w n i) (hsum : ∀ n, ∑ i, w n i = 1)
    (hmatched : Tendsto (fun n => overlap (p n)
      (fun x => fiberMass (observable n) (p n) (observable n x) * c n x)) atTop (𝓝 0)) :
    Tendsto (fun n => overlap (p n) (fun x => w n (observable n x) * c n x)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le
      (sum_nonneg fun x _ => le_min (hp n x) (mul_nonneg (hw n _) (hc n x)))
  · intro ε hε
    let L : ℝ := max 1 (2 / ε)
    have hL : 1 ≤ L := le_max_left _ _
    have hLp : 0 < L := zero_lt_one.trans_le hL
    have hprod : 2 ≤ L * ε := (div_le_iff₀ hε).1 (le_max_right _ _)
    have hInv : 1 / L ≤ ε / 2 := by
      apply (div_le_iff₀ hLp).2
      nlinarith
    filter_upwards [(tendsto_order.1 hmatched).2 (ε / (2 * L)) (by positivity)]
      with n hn
    have hsmall := (lt_div_iff₀ (show 0 < 2 * L by positivity)).1 hn
    have h := overlap_reweighted_le (observable n) (p n) (c n) (w n)
      (hp n) (hc n) (hw n) (hsum n) L hL
    nlinarith

#print axioms overlap_eq_one_sub_half_l1
#print axioms overlap_reweighted_le
#print axioms tendsto_overlap_reweighted

end JSP960.FiberMixture
