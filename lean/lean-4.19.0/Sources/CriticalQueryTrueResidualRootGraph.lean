module

public import CriticalQueryTrueResidualCanonicalMixture
public import CriticalQueryTrueResidualSecondMoment
public import CriticalQueryTrueResidualPerronRate
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable Reference
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

def residualRootCursor (R : Finset V) (v : V) (k : ℕ)
    (hk : k≤(R.erase v).card) : CanonicalCursor V :=
  ⟨actualRestart (initialState R) v,k,hk⟩

theorem true_rooted_component_count_mean
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (v : V) (hv : v∈R)
    (k n : ℕ) (hk : k≤(R.erase v).card) (f : ℕ→ℝ) :
    pathMean (pathLaw (trueComponentKernel G (residualRootCursor R v k hk)) [] n)
      (fun w=>f (aliveCount (fun o : Arrival (V:=V)=>o≠none) n w)) =
        sliceMean (R.erase v) k (fun S=>f (min n (rootedSampleComponent G (insert v S) v).card)) := by
  rw [canonical_component_tape_mean]
  change sliceMean (R.erase v) k (fun S=>f (fixedSampleComponentPops G S n (actualRestart (initialState R) v)))=_
  unfold sliceMean
  congr 1
  apply sum_congr rfl
  intro S hS
  dsimp only
  rw [fixedSampleComponentPops_root_with_hidden_sample G R S v hv (mem_powersetCard.mp hS).1 n]

omit [Fintype V] [DecidableEq V] in
theorem rootedSampleComponent_subset (G : SimpleGraph V) (S : Finset V) (v : V) :
    rootedSampleComponent G S v⊆S := by
  classical
  exact filter_subset _ _

theorem true_rooted_component_counts_capped_second
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (v : V) (hv : v∈R)
    (k n Δ : ℕ) (hk : k≤(R.erase v).card)
    (hOne : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (hN : 0<(R.erase v).card)
    (hLoss : ((n*Δ:ℕ):ℝ)≤δ*((R.erase v).card:ℝ)/4)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hRow : ∀ x,((k:ℝ)/(R.erase v).card)*(∑ y∈neighbors G x,φ y)≤(1-δ)*φ x) :
    sliceMean (R.erase v) k (fun S=>((min n (rootedSampleComponent G (insert v S) v).card:ℕ):ℝ)^2)
      ≤16384/δ^3 := by
  let T := residualRootCursor R v k hk
  have hQ : active T.state.queue=[v] := by simp [T,residualRootCursor,actualRestart,fifo_exact_restart]
  let p := (k:ℝ)/((R.erase v).card-n*Δ:ℕ)
  have H (x : V) := residual_rate_enlarge_half_gap (R.erase v).card (n*Δ) k
    δ (∑ y∈neighbors G x,φ y) (φ x) hN hδ.le hδ1
    ((by norm_num : (0:ℝ)≤1/2).trans (hφ x).1) hLoss (hRow x)
  have hM := true_component_single_root_second_moment G T v hQ p δ (by unfold p; positivity) hδ φ hφ
    (fun x=>(H x).2) n Δ hOne hΔ (H v).1 le_rfl
  rw [←true_rooted_component_count_mean G R v hv k n hk (fun j=>(j:ℝ)^2)]
  exact hM

end
end JSP960.CriticalQuery.FixedSample
