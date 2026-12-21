module

public import QuantitativeChainLoss
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

/-! # Exact telescoping on the recursively rounded interval tree

Each internal node is recorded as a pair of its left endpoint and its
length. A finite recursion budget avoids dependent recursion on intervals.
A budget equal to the root length reaches every singleton.
-/

namespace QuantitativeChainLoss
open Real SpinChain ChainOrder Scales BlockLoss QuantitativeChain
noncomputable section

variable {L s n k : ℕ} {σ : ℝ}

noncomputable def tree (σ : ℝ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | k+1, s, n =>
    if 2 ≤ n then
      (s,n) :: (List.ofFn fun i : Fin (count n σ) =>
        tree σ k (s + off n (count n σ) i) (len n (count n σ) i)).flatten
    else []

theorem children_shorter (hσ : 0 ≤ σ) (hu : σ < 1) (hn : 2 ≤ n)
    (i : Fin (count n σ)) : len n (count n σ) i < n := by
  have hnt : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have ht : (len n (count n σ) i : ℝ) < n := by
    refine ((lengths hσ hu hn).2 i).2.2.trans_lt ?_
    simpa only [rpow_one] using
      rpow_lt_rpow_of_exponent_lt hnt (show ratio σ < 1 by unfold ratio delta; linarith)
  exact_mod_cast ht

/-- The recursion budget no longer changes the tree once it reaches the root length. -/
theorem stable (hσ : 0 ≤ σ) (hu : σ < 1) (hk : n ≤ k) (s : ℕ) :
    tree σ (k+1) s n = tree σ k s n := by
  induction k generalizing s n with
  | zero => simp [tree, show ¬2 ≤ n by omega]
  | succ k ih =>
    by_cases hn : 2 ≤ n
    · conv_lhs => rw [tree, ite_eq_left hn]
      conv_rhs => rw [tree, ite_eq_left hn]
      congr 3
      funext i
      exact ih (Nat.le_of_lt_succ (lt_of_lt_of_le (children_shorter hσ hu hn i) hk)) _
    · conv_lhs => rw [tree, ite_eq_right hn]
      conv_rhs => rw [tree, ite_eq_right hn]

theorem internal {u : ℕ × ℕ} (h : u ∈ tree σ k s n) :
    2 ≤ u.2 ∧ s ≤ u.1 ∧ u.1 + u.2 ≤ s+n := by
  induction k generalizing s n with
  | zero => simp [tree] at h
  | succ k ih =>
    rw [tree] at h
    split at h
    · rename_i hn
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨hn,le_rfl,le_rfl⟩
      obtain ⟨l,hl,hh⟩ := List.mem_flatten.mp h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨h₀,h₁,h₂⟩ := ih hh
      exact ⟨h₀,(Nat.le_add_right s _).trans h₁,(h₂.trans (inside s n (count n σ) i))⟩
    · simp at h

private theorem sum_lists {α : Type} (f : α → ℝ) (l : List (List α)) :
    (l.flatten.map f).sum = (l.map (fun r => (r.map f).sum)).sum := by
  simp [Function.comp_def]

def mass (σ : ℝ) (z : Spin L × Spin L) (u : ℕ × ℕ) :=
  (u.2 : ℝ) * splitLoss u.1 u.2 σ z

theorem telescope (hσ : 0 ≤ σ) (hu : σ < 1) (hn : 0 < n)
    (hk : n ≤ k) (z : Spin L × Spin L) (s : ℕ) :
    ((tree σ k s n).map (mass σ z)).sum =
      (n : ℝ) * (1 - |meanOn (site z) s n|) := by
  induction k generalizing s n with
  | zero => omega
  | succ k ih =>
    by_cases h : 2 ≤ n
    · rw [tree, ite_eq_left h, List.map_cons, List.sum_cons, sum_lists, List.map_ofFn,
        Fin.sum_ofFn]
      let b := count n σ
      have ⟨⟨hb,_⟩,hsize⟩ := lengths hσ hu h
      have hw := weights (n := n) (b := b) hn (by unfold b; omega)
      have he (i : Fin b) :
          ((tree σ k (s + off n b i) (len n b i)).map (mass σ z)).sum =
            (n : ℝ) * (wt n b i - wt n b i * |child s n σ z i|) := by
        have hlt := children_shorter hσ hu h i
        rw [ih (hsize i).1 (Nat.le_of_lt_succ (hlt.trans_le hk))]
        unfold wt child b
        field_simp
      simp only [Function.comp_apply]
      rw [Finset.sum_congr rfl (fun i _ => he i), ← Finset.mul_sum,
        Finset.sum_sub_distrib, hw]
      unfold mass splitLoss mag b
      ring
    · have h1 : n = 1 := by omega
      subst n
      simp [tree, meanOn, Nat.Ico_succ_singleton, abs_site]

def share (L : ℕ) (σ : ℝ) (z : Spin L × Spin L) (u : ℕ × ℕ) :=
  (u.2 : ℝ) / L * splitLoss u.1 u.2 σ z

theorem chain_loss (hσ : 0 ≤ σ) (hu : σ < 1) (hL : 0 < L) (z : Spin L × Spin L) :
    1 - |overlap z| = ((tree σ L 0 L).map (share L σ z)).sum := by
  have hm (l : List (ℕ × ℕ)) : (l.map (share L σ z)).sum =
      (l.map (mass σ z)).sum / (L : ℝ) := by
    induction l with
    | nil => simp
    | cons u t ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, add_div]
      unfold share mass
      ring
  rw [hm, telescope hσ hu hL le_rfl, overlap]
  field_simp

def pathLoss (σ : ℝ) (z : Spin L × Spin L) (l : List (ℕ × ℕ)) (i : ℕ) :=
  (l.map (fun u => if i ∈ Finset.Ico u.1 (u.1 + u.2) then splitLoss u.1 u.2 σ z else 0)).sum

theorem via_sites (z : Spin L × Spin L) (l : List (ℕ × ℕ))
    (hl : ∀ u ∈ l, s ≤ u.1 ∧ u.1 + u.2 ≤ s+n) :
    ∑ i ∈ Finset.Ico s (s+n), pathLoss σ z l i = (l.map (mass σ z)).sum := by
  induction l with
  | nil => simp [pathLoss]
  | cons u t ih =>
    have hh := hl u (by simp)
    have hsub := Finset.Ico_subset_Ico hh.1 hh.2
    have ht := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
    unfold pathLoss at *
    rw [List.map_cons, List.sum_cons]
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ht]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    simp [mass]

theorem path_average (hσ : 0 ≤ σ) (hu : σ < 1) (hL : 0 < L) (z : Spin L × Spin L) :
    1 - |overlap z| =
      (∑ i : Fin L, pathLoss σ z (tree σ L 0 L) i) / (L : ℝ) := by
  have h := via_sites (σ := σ) (s := 0) (n := L) z (tree σ L 0 L)
    (fun _ h => (internal h).2)
  rw [zero_add, Nat.Ico_zero_eq_range] at h
  rw [Fin.sum_univ_eq_sum_range, h, telescope hσ hu hL le_rfl, overlap]
  field_simp

theorem no_duplicates (hσ : 0 ≤ σ) (hu : σ < 1) (k s n : ℕ) :
    (tree σ k s n).Nodup := by
  induction k generalizing s n with
  | zero => simp [tree]
  | succ k ih =>
    rw [tree]
    split
    · rename_i hn
      rw [List.nodup_cons, List.nodup_flatten, List.pairwise_ofFn]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        obtain ⟨l,hl,hh⟩ := List.mem_flatten.mp h
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
        have hsize := (internal hh).2.2
        have hlt := children_shorter hσ hu hn i
        change s + n ≤ s + off n (count n σ) i + len n (count n σ) i at hsize
        have hstart := (internal hh).2.1
        change s + off n (count n σ) i ≤ s at hstart
        omega
      · intro l hl
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
        exact ih _ _
      · intro i j hij
        apply List.disjoint_left.mpr
        intro u hi hj
        have ⟨hpos,_,hi'⟩ := internal hi
        have hj' := (internal hj).2.1
        have hsep := consecutive s n (count n σ) (show i.val < j.val from hij)
        omega
    · exact List.nodup_nil

/-- The sum is over the set of distinct internal intervals. -/
theorem sum_intervals (hσ : 0 ≤ σ) (hu : σ < 1) (hL : 0 < L) (z : Spin L × Spin L) :
    1 - |overlap z| = ∑ u ∈ (tree σ L 0 L).toFinset,
      (u.2 : ℝ) / L * splitLoss u.1 u.2 σ z := by
  exact (chain_loss hσ hu hL z).trans
    (List.sum_toFinset (share L σ z) (no_duplicates hσ hu L 0 L)).symm

end
end QuantitativeChainLoss
