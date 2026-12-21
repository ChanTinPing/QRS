module

public import CriticalQueryMixingConnectorPotential
public import CriticalQueryPerronPrivateRows
@[expose] public section

/-! The uniform ordinary host walk reaches the entrywise Perron
bound. This converts the actual depleted-sibling connector's start
cap into a concrete O(1/N) number from the host spectral gap. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def ordinaryNeighborLaw (G : SimpleGraph V) [DecidableRel G.Adj]
    (hN : ∀ x,(neighbors G x).Nonempty) (x : V) : FiniteLaw V :=
  uniformRootLaw (neighbors G x) (hN x)

theorem ordinary_walk_reach_le_scaled_host_iterate (G : SimpleGraph V) [DecidableRel G.Adj]
    (hN : ∀ x,(neighbors G x).Nonempty) (p : ℝ)
    (hP : ∀ x,1/((neighbors G x).card:ℝ)≤p)
    (z : V) (s : ℕ) (x : V) :
    targetReach (ordinaryNeighborLaw G hN) z s x≤(hostStep G p)^[s] (rowSeed z) x := by
  induction s generalizing x with
  | zero =>
    change (if x=z then (1:ℝ) else 0)≤rowSeed z x
    unfold rowSeed
    split <;> simp_all
  | succ s ih =>
    rw [targetReach,Function.iterate_succ_apply']
    apply (show pathMean (ordinaryNeighborLaw G hN x) (targetReach (ordinaryNeighborLaw G hN) z s)≤
        p*∑ y∈neighbors G x,targetReach (ordinaryNeighborLaw G hN) z s y from ?_).trans
    · have hp : 0≤p := (by positivity : 0≤1/((neighbors G x).card:ℝ)).trans (hP x)
      unfold hostStep
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun y _=>ih y)) hp
    · let f := targetReach (ordinaryNeighborLaw G hN) z s
      unfold pathMean ordinaryNeighborLaw uniformRootLaw
      simp only [ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter,←mul_sum]
      exact mul_le_mul_of_nonneg_right (hP x)
        (sum_nonneg (fun y _=>targetReach_nonnegative (ordinaryNeighborLaw G hN) z s y))

theorem physical_host_connector_start_perron
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hN : ∀ x,(neighbors G x).Nonempty) (p ξ ω γ N : ℝ)
    (hP : ∀ x,1/((neighbors G x).card:ℝ)≤p)
    (φ : V→ℝ) (hφ : ∀ x,hostStep G p φ x=ξ*φ x)
    (hξ : 0<ξ) (hω : 0≤ω) (hγ : 0<γ)
    (hN' : 0<N) (hnorm : N≤hostDot φ φ)
    (hφ0 : ∀ x,0≤φ x) (hφ2 : ∀ x,φ x≤2)
    (hcontract : ∀ h,hostDot h φ=0→euclid (hostStep G p h)≤ω*euclid h)
    (s : ℕ) (hmix : ω^s≤ξ^s/N) (x z : V) :
    connectorPotential (ordinaryNeighborLaw G hN) z γ (γ^s*(5*ξ^s/N)) s x≤1 := by
  have hκ : 0<γ^s*(5*ξ^s/N) := by positivity
  apply connector_initial_le_one _ _ _ _ _ hκ
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hγ.le _)
  exact (ordinary_walk_reach_le_scaled_host_iterate G hN p hP z s x).trans
    (perron_row_long_upper G p ξ ω φ (hN'.trans_le hnorm) hξ.le hω hφ hcontract s x z N hN'
      hnorm (hφ0 x) (hφ2 x) (hφ2 z) hmix)

#print axioms physical_host_connector_start_perron
end
end JSP960.CriticalQuery.FixedSample

