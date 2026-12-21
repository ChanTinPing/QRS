module

public import ERLocalBudget
@[expose] public section

/-! A local marked-walk criterion on the same observed law as the
entropy estimate. All expectations include failed public packings. -/
noncomputable section
namespace Response.ERLower.Macro
open Finset Filter Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {d : ℝ} {k : ℕ} [NeZero k] {H : ℕ → ℕ}
    (hd : 0 < d) (K : ℕ → ℕ)
    (Q : ∀ i, Draw d K i → Probe.Law (ObservedPairs (M d (K i) i) (H i)))

def Local (k : ℕ) :=
  ∀ t : ℝ, 0 < t → ∃ r : ℕ, ∀ᶠ i in atTop,
    ∃ P : Draw d K i → Probe.Law (MarkedSample (M d (K i) i) k),
      (∀ z, push (P z) (observe (H i)) = Q i z) ∧
      avg (tensor (q hd (K i) i)) (fun z => avg (P z)
        (fun s => (charge (H i) r (word d K i z) s:ℝ))) ≤ t * host i

theorem min_vanish (loc : Local hd K Q k) :
    Tendsto (fun i => expectedMin k (tensor (q hd (K i) i)) (word d K i) (Q i) / host i)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun t ht => ?_
  obtain ⟨r,h⟩ := loc (t/2) (half_pos ht)
  filter_upwards [h] with i hi
  obtain ⟨P,proj,pay⟩ := hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (div_nonneg (expectedMin_nonneg _ _ _) (Nat.cast_nonneg _))]
  exact ((div_le_iff₀ (by exact_mod_cast NeZero.pos (host i) : 0 < (host i:ℝ))).mpr
    ((expectedMin_le _ _ _ P proj r).trans pay)).trans_lt (half_lt_self ht)

theorem raw_local (hB : Tendsto (fun i => (B (K i):ℝ)/host i) atTop (𝓝 0))
    (hK : Tendsto K atTop atTop)
    (hCost : Tendsto (fun i => avg (tensor (q hd (K i) i)) (fun z =>
      flatCost (Q i z)) / (host i:ℝ)) atTop (𝓝 0))
    (hH : Tendsto (fun i => (H i:ℝ)/host i) atTop (𝓝 0))
    (loc : Local hd K Q k) : RawRepair k d := by
  have b := budget_vanish (fun i => expectedMin_nonneg _ _ _) (min_vanish hd K Q loc) hH
  exact raw hd K hB hK Q hCost b (Eventually.of_forall fun i =>
    expectedMin_success _ _ _ (Nat.le_ceil _))

#print axioms raw_local
end Response.ERLower.Macro
