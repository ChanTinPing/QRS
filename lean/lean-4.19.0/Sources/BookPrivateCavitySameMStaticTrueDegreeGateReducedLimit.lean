module

public import BookPrivateCavitySameMStaticTrueDegreeGateReducedPrune
public import BookPrivateCavitySameMStaticTrueDegreeGateSynchronized
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology
noncomputable section

theorem degree_gate_sync_one_rebuilt_approx (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (u v : ℕ) (s0 : Offer) (T : Finset Offer) (τ : Offer) (hτ : τ∈T)
    (hRoot : canonicalEdge u v∉τ.edges) {d k : ℕ} (hdk : d+1≤k) :
    let s := degreeGateCoverStart u v s0
    |degreeGateSyncPay s T (0,1) (fun _=>true) τ k 1 -
      degreeGateFiniteRoot s (degreeGateReducedTypes T τ) (0,1) (fun _=>true) d| ≤
      degreeGateTail (T.card:ℝ) (3*(T.card:ℝ)) d := by
  intro s
  let a := degreeGateLayers T s d
  let c := degreeGateLayers T s k
  let G := (degreeGateFiltered c.graph (degreeGateSameType c τ)).toFinset
  let p (t : Offer) := decide (t∈a.roster)
  have hType : degreeGateTyped s T := by
    intro t ht
    have hh : t∈(∅:Finset Offer) := ht
    simp at hh
  have hS : (0,1)∈s.graph := (degree_gate_tree_start u v s0).root_mem
  have hKeep : ∀ t∈(degreeGateLayers T s d).roster,(fun _=>true) t=p t := by
    intro t ht
    have hh : t∈a.roster := ht
    simp [p,hh]
  have hBound := degree_gate_physical_rank_tail μ s T hType k d G (0,1) hS (fun _=>true) p hKeep
  change |degreeGateRankMass c.roster G (0,1) (fun _=>true) - degreeGateRankMass c.roster G (0,1) p| ≤
    degreeGateTail (T.card:ℝ) (3*(T.card:ℝ)) d at hBound
  have hFilter : (c.roster.toList.filter p).toFinset=a.roster := by
    ext t
    simp only [List.mem_toFinset,List.mem_filter,mem_toList,p,decide_eq_true_eq]
    exact ⟨And.right, fun ht=>⟨(degree_gate_layers_extends s T (by omega : d≤k)).roster_sub ht,ht⟩⟩
  have hSelect := degree_gate_rank_mass_filter c.roster.toList (nodup_toList _) p (fun _=>true) G (0,1)
  simp only [toList_toFinset,Bool.and_true,hFilter] at hSelect
  have hRebuilt := degree_gate_rank_mass_pruned_to_rebuilt u v s0 T τ hτ hRoot hdk
  dsimp only at hRebuilt
  rw [hSelect,hRebuilt] at hBound
  simpa only [degreeGateSyncPay,degree_gate_mean_one,empty_union,toList_toFinset,
    degreeGateFiniteRootPruned,degreeGateFiniteRoot] using hBound

theorem degree_gate_sync_one_rebuilt_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (u v : ℕ) (s0 : Offer) (T : Finset Offer) (τ : Offer) (hτ : τ∈T)
    (hRoot : canonicalEdge u v∉τ.edges) (L R : ℝ) :
    let s := degreeGateCoverStart u v s0
    Tendsto (fun k=>degreeGateSyncPay s T (0,1) (fun _=>true) τ k 1) atTop (𝓝 L) →
    Tendsto (degreeGateFiniteRoot s (degreeGateReducedTypes T τ) (0,1) (fun _=>true)) atTop (𝓝 R) →
    L=R := by
  intro s hL hR
  have hGap := ((hL.comp (tendsto_add_atTop_nat 1)).sub hR).abs
  have hZero := degree_gate_tail_tendsto_zero (T.card:ℝ) (3*(T.card:ℝ)) (by positivity) (by positivity)
  have hBounds := fun d : ℕ =>
    degree_gate_sync_one_rebuilt_approx μ u v s0 T τ hτ hRoot (d:=d) (k:=d+1) le_rfl
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' hGap hZero hBounds) (abs_nonneg _)))
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
