module

public import CriticalQueryFIFOPrefixPropagation
public import CriticalQueryActualRates
@[expose] public section

/-!
# Summing actual FIFO bin errors without paying the bin count for bias
A centered signed cohort estimate is paid once per bin. In contrast,
coefficient/degree calibration is paid once per old slot, and the full
raw-to-clipped correction is paid once per batch. Shallow generations use
only the total queue width (no bin count at all).
-/
namespace JSP960.CriticalQuery.FIFO
open Finset
noncomputable section
variable {V J : Type*}

theorem weight_sub (u v : V → ℝ) (L : List V) :
    weight (fun x => u x-v x) L = weight u L-weight v L := by
  induction L with
  | nil => simp [weight]
  | cons x L ih =>
    simp only [weight,List.map_cons,List.sum_cons] at *
    rw [ih]
    ring

theorem weight_const (a : ℝ) (L : List V) :
    weight (fun _ => a) L = L.length*a := by
  induction L with
  | nil => simp [weight]
  | cons x L ih =>
    simp only [weight,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    rw [ih]; ring

theorem per_bin_error (f c : V → ℝ) (curr next : List V) (off len : ℕ)
    (ε η a : ℝ) (hcurr : ∀ k, |weight f (curr.take k)| ≤ ε)
    (hnext : ∀ k, |weight f (next.take k)| ≤ ε)
    (hcoeff : ∀ z, |c z-f z-a| ≤ η) :
    let L := segment (curr++next) off len
    |weight c L-a*L.length| ≤ 4*ε+η*L.length := by
  let L := segment (curr++next) off len
  have hw := two_cohort_score_le f curr next off len ε hcurr hnext
  have hg := weight_abs_le (fun z => c z-f z-a) L η (fun z _ => hcoeff z)
  rw [weight_sub,weight_sub,weight_const] at hg
  have he : weight c L-a*L.length = weight f L+(weight c L-weight f L-L.length*a) := by ring
  change |weight c L-a*L.length| ≤ 4*ε+η*L.length
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hw hg).trans_eq (by ring))

/-- A fixed past determines these particular bins. They may have been
chosen adaptively: the hypotheses already control every cohort prefix. -/
theorem all_deep_bins (f c : V → ℝ) (curr next : List V)
    (bins : Finset J) (off len : J → ℕ) (ε η a W : ℝ)
    (hcurr : ∀ k, |weight f (curr.take k)| ≤ ε)
    (hnext : ∀ k, |weight f (next.take k)| ≤ ε)
    (hcoeff : ∀ z, |c z-f z-a| ≤ η) (hη : 0 ≤ η)
    (hW : ∑ j ∈ bins, ((segment (curr++next) (off j) (len j)).length : ℝ) ≤ W) :
    (∑ j ∈ bins, |weight c (segment (curr++next) (off j) (len j)) -
      a*(segment (curr++next) (off j) (len j)).length|) ≤ 4*ε*bins.card+η*W := by
  have hh := sum_le_sum (s := bins) (fun j _ =>
    per_bin_error f c curr next (off j) (len j) ε η a hcurr hnext hcoeff)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hh
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hW hη])

/-- Shallow cohorts need no concentration and charge only total queue width. -/
theorem all_shallow_bins (c : V → ℝ) (curr next : List V)
    (bins : Finset J) (off len : J → ℕ) (B a W : ℝ)
    (hc : ∀ z, |c z| ≤ B) (hB : 0 ≤ B)
    (hW : ∑ j ∈ bins, ((segment (curr++next) (off j) (len j)).length : ℝ) ≤ W) :
    (∑ j ∈ bins, |weight c (segment (curr++next) (off j) (len j)) -
      a*(segment (curr++next) (off j) (len j)).length|) ≤ (B+|a|)*W := by
  have hh (j : J) :
      let L := segment (curr++next) (off j) (len j)
      |weight c L-a*L.length| ≤ (B+|a|)*L.length := by
    let L := segment (curr++next) (off j) (len j)
    have h0 := abs_sub_le (weight c L) 0 (a*L.length)
    simp only [sub_zero,zero_sub,abs_neg,abs_mul,
      abs_of_nonneg (show (0:ℝ) ≤ L.length by positivity)] at h0
    exact h0.trans ((add_le_add (weight_abs_le c L B (fun z _ => hc z)) (le_refl _)).trans_eq (by ring))
  have h := sum_le_sum (s := bins) (fun j _ => hh j)
  rw [← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left hW (add_nonneg hB (abs_nonneg a)))

/-- Full weighted compensation summary for the given realized path.
The final probability argument need only supply the actual numbers of
early steps, uniform deep-bin estimates, and the genuine clipping budget. -/
theorem path_deep_shallow_budget {I : Type*} [DecidableEq I]
    (deep shallow : Finset I) (q err : I → ℝ) (Q Ed Es : ℝ)
    (hQ : ∀ i ∈ deep∪shallow, 0 ≤ q i ∧ q i ≤ Q)
    (herr : ∀ i ∈ deep∪shallow, 0 ≤ err i)
    (hd : ∀ i ∈ deep, err i ≤ Ed) (hs : ∀ i ∈ shallow, err i ≤ Es)
    (hDisj : Disjoint deep shallow) :
    (∑ i ∈ deep∪shallow, q i*err i) ≤ Q*(deep.card*Ed+shallow.card*Es) := by
  rw [sum_union hDisj,mul_add]
  apply add_le_add
  · have h := sum_le_sum (s := deep) (fun i hi => mul_le_mul
      (hQ i (mem_union.mpr (Or.inl hi))).2 (hd i hi)
      (herr i (mem_union.mpr (Or.inl hi))) ((hQ i (mem_union.mpr (Or.inl hi))).1.trans
          (hQ i (mem_union.mpr (Or.inl hi))).2))
    exact h.trans_eq (by simp [nsmul_eq_mul]; ring)
  · have h := sum_le_sum (s := shallow) (fun i hi => mul_le_mul
      (hQ i (mem_union.mpr (Or.inr hi))).2 (hs i hi)
      (herr i (mem_union.mpr (Or.inr hi))) ((hQ i (mem_union.mpr (Or.inr hi))).1.trans
          (hQ i (mem_union.mpr (Or.inr hi))).2))
    exact h.trans_eq (by simp [nsmul_eq_mul]; ring)

#print axioms per_bin_error
#print axioms all_deep_bins
#print axioms all_shallow_bins
#print axioms path_deep_shallow_budget
end
end JSP960.CriticalQuery.FIFO

