module

public import CriticalQueryTrueResidualForestNativeCorePlantedDepletion
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestPlantedReachSet (G : SimpleGraph V) (S K : Finset V) : Finset V :=
  univ.filter (forestSeedReachable G S K)

theorem forest_planted_physical_quota_depletion (G : SimpleGraph V) [DecidableRel G.Adj]
    (K S : Finset V) (hKS : K⊆S) (seedNodup : K.toList.Nodup) {F : LiveState V}
    {ys : List (Observation V)}
    (hr : TrueBFSRun G S (forestPlantedFIFOState univ K.toList) ys F)
    (hn : ∀ x,.restart x∉ys) :
    let U₀ := (univ : Finset V)\K
    (S∩F.unseen).card≤(S∩U₀).card ∧
      (S∩U₀).card≤(S∩F.unseen).card+(forestPlantedReachSet G S K).card := by
  let U₀ := (univ : Finset V)\K
  have hK : F.roots=K := by
    simpa [forestPlantedFIFOState] using hr.roots_eq_no_restart G S hn
  have hU := hr.actual_population G S univ (by simp [forestPlantedFIFOState,actualUnseen,neighborUnion])
  have hF : F.unseen⊆U₀ := by
    rw [hU,hK]
    intro x hx
    obtain ⟨hU,hN⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hU,fun hk=>hN (mem_union_left _ hk)⟩
  have hJ := hr.invariant G S (forest_planted_fifo_start G univ S K.toList seedNodup
    (by simpa using hKS) (subset_univ _))
  have hReach := (forest_seeded_fifo_reachability G univ S K.toList
    (by simpa using hKS) hr hn).1
  have hSub : (S∩U₀)\(S∩F.unseen)⊆forestPlantedReachSet G S K := by
    intro x hx
    have hs := (mem_inter.mp (mem_sdiff.mp hx).1).1
    have hnx : x∉F.unseen := fun h=> (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hs,h⟩)
    have hP : x∈F.processed∪oldActive F := by
      rcases mem_union.mp (hJ.2.2.2.2.2.1 hs) with h|h
      · exact h
      · exact False.elim (hnx h)
    simpa [forestPlantedReachSet] using hReach x hP
  have hSub' : S∩F.unseen⊆S∩U₀ := inter_subset_inter Subset.rfl hF
  change (S∩F.unseen).card≤(S∩U₀).card ∧ (S∩U₀).card≤_
  have hCard := card_le_card hSub
  exact ⟨card_le_card hSub',by
    rw [card_sdiff_of_subset hSub'] at hCard
    omega⟩

#print axioms forest_planted_physical_quota_depletion
end
end JSP960.CriticalQuery.FixedSample
