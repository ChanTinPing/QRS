module

public import ERStageSum
public import ERLocalFactory
@[expose] public section

/-! A bound on the cumulative difference of the two true observation
entropies suffices, even if some individual steps have positive cost. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {d : ℝ} (hd : 0 < d) {K H : ℕ → ℕ}

def overhead (d : ℝ) (K H : ℕ → ℕ) (i : ℕ) :=
  (2*H i+6*B (K i):ℝ) * (1+2*log (2*(M d (K i) i)+1:ℝ)) / host i

def Small (d : ℝ) (K H : ℕ → ℕ) := Tendsto (overhead d K H) atTop (𝓝 0)

theorem sizes (h : Small d K H) :
    Tendsto (fun i => (H i:ℝ)/host i) atTop (𝓝 0) ∧
    Tendsto (fun i => (B (K i):ℝ)/host i) atTop (𝓝 0) ∧
    Tendsto (fun i => (H i+3*B (K i):ℝ)/host i) atTop (𝓝 0) := by
  have up (i : ℕ) : (H i+3*B (K i):ℝ)/host i ≤ overhead d K H i := by
    have l : 0 ≤ log (2*(M d (K i) i)+1:ℝ) := log_nonneg (le_add_of_nonneg_left (by positivity))
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have z := mul_nonneg (show 0 ≤ (2*H i+6*B (K i):ℝ) by positivity) l
    linarith [Nat.cast_nonneg (α:=ℝ) (H i),Nat.cast_nonneg (α:=ℝ) (B (K i))]
  have both := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => by positivity) up
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds both
    (fun _ => by positivity) (fun _ => div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds both
    (fun _ => by positivity) (fun i => div_le_div_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α:=ℝ) (H i),Nat.cast_nonneg (α:=ℝ) (B (K i))]) (by positivity)),
    both⟩

include hd in
theorem enough_macros (h : Small d K H) :
    ∀ᶠ i in atTop, start (B (K i)) (H i) ≤ N d (K i) i := by
  obtain ⟨_,small,lim⟩ := sizes h
  filter_upwards [lim.eventually (gt_mem_nhds (show 0 < d/4 by positivity)),
    (density hd K small).eventually (lt_mem_nhds (half_lt_self hd))] with i hi hi'
  have hn : 0 < (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  rw [div_lt_iff₀ hn] at hi
  rw [lt_div_iff₀ hn] at hi'
  have le : H i+3*B (K i) ≤ M d (K i) i := by
    exact_mod_cast (show (H i+3*B (K i):ℝ) ≤ M d (K i) i by linarith)
  exact Nat.le_of_mul_le_mul_right ((start_bounds (B_pos (K i))).2.trans le) (B_pos _)

abbrev Process (K H : ℕ → ℕ) := ∀ i, Stages (Z (K i)) (B (K i)) (H i)

def Estimate (P : Process K H) :=
  ∀ ε > 0, ∀ᶠ i in atTop,
    summed (tag hd (K i)) (P i) (N d (K i) i) ≤ ε * host i

theorem cost_limit (P : Process K H) (h : Small d K H) (est : Estimate hd P) :
    Tendsto (fun i => cost (tag hd (K i)) (P i) (N d (K i) i)/host i) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [enough_macros hd h,est (ε/2) (half_pos he),
    h.eventually (gt_mem_nhds (half_pos he))] with i big hi low
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (cost_nonneg _ _ _) (by positivity))]
  have hn : 0 < (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  apply (div_le_div_of_nonneg_right (sum_cost _ (P i) _ (B_pos _) big) hn.le).trans_lt
  rw [add_div]
  exact (add_lt_add_of_le_of_lt ((div_le_iff₀ hn).mpr hi) low).trans_eq (add_halves ε)

def terminal (d : ℝ) (P : Process K H) (i : ℕ) :
    Draw d K i → Probe.Law (ObservedPairs (M d (K i) i) (H i)) := P i (N d (K i) i)

theorem raw_stages {k : ℕ} [NeZero k] (P : Process K H)
    (hK : Tendsto K atTop atTop) (h : Small d K H)
    (est : Estimate hd P) (loc : Local hd K (terminal d P) k) : RawRepair k d :=
  raw_local hd K (terminal d P) (sizes h).2.1 hK (cost_limit hd P h est) (sizes h).1 loc

#print axioms raw_stages
end Response.ERLower.Macro
