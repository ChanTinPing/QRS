module

public import CriticalQueryTrueResidualRootSizeTail
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable Reference
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Actual (untruncated) induced residual component second moment.
The finite exact-slice cutoff PSD argument pays just its all-pop
exception beyond n. This carries the usual O(δ⁻³) rooted moment whenever
the displayed exponential tail times (k+1)² is negligible. -/
theorem true_rooted_component_full_second
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (v : V) (hv : v∈R)
    (k n Δ : ℕ) (hk : k≤(R.erase v).card)
    (hOne : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (hN : 0<(R.erase v).card)
    (hLoss : ((n*Δ:ℕ):ℝ)≤δ*((R.erase v).card:ℝ)/4)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hRow : ∀ x,((k:ℝ)/(R.erase v).card)*(∑ y∈neighbors G x,φ y)≤(1-δ)*φ x) :
    sliceMean (R.erase v) k (fun S=>((rootedSampleComponent G (insert v S) v).card:ℝ)^2)
      ≤16384/δ^3+((k:ℝ)+1)^2*((1+δ/8)*Real.exp (-(δ^2/256*(n:ℝ)))) := by
  classical
  let C := fun S=> (rootedSampleComponent G (insert v S) v).card
  let f (S) := ((min n (C S):ℕ):ℝ)^2
  let g (S) : ℝ := if n≤C S then 1 else 0
  let u := ((k:ℝ)+1)^2
  have H : sliceMean (R.erase v) k (fun S=>(C S:ℝ)^2)≤
      sliceMean (R.erase v) k (fun S=>f S+u*g S) := by
    unfold sliceMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro S hS
    by_cases h : n≤C S
    · have hC : (C S:ℝ)≤(k:ℝ)+1 := by
        have Hp := card_le_card (rootedSampleComponent_subset G (insert v S) v)
        have Hp' : (insert v S).card≤k+1 := by
          have HS := card_insert_le v S
          rw [(mem_powersetCard.mp hS).2] at HS
          exact HS
        exact_mod_cast (Hp.trans Hp')
      have hh : (C S:ℝ)^2≤u := pow_le_pow_left₀ (by positivity) hC 2
      simp only [g,h,ite_true,mul_one]
      exact hh.trans (le_add_of_nonneg_left (sq_nonneg _))
    · simp only [g,h,ite_false,mul_zero,add_zero,f,Nat.min_eq_right (by omega : C S≤n),le_refl]
  rw [sliceMean_add,sliceMean_smul] at H
  have h1 : sliceMean (R.erase v) k f≤16384/δ^3 :=
    true_rooted_component_counts_capped_second G R v hv k n Δ hk hOne hΔ δ hδ hδ1 hN hLoss φ hφ hRow
  have h2 : sliceMean (R.erase v) k g≤(1+δ/8)*Real.exp (-(δ^2/256*(n:ℝ))) :=
    true_rooted_component_size_tail G R v hv k n Δ hk hOne hΔ δ hδ.le hδ1 hN hLoss φ hφ hRow
  exact H.trans (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)))

end
end JSP960.CriticalQuery.FixedSample
