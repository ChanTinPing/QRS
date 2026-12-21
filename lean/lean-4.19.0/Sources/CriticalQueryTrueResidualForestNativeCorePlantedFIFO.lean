module

public import CriticalQueryTrueResidualForestNativeCoreJanossyReplay
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestPlantedFIFOState (U : Finset V) (seed : List V) : LiveState V :=
  ⟨⟨0,seed,[]⟩,∅,U\seed.toFinset,seed.toFinset⟩

theorem forest_planted_fifo_start (G : SimpleGraph V) (U S : Finset V) (seed : List V)
    (hSeed : seed.Nodup) (hSeedS : seed.toFinset⊆S) (hS : S⊆U) :
    liveInvariant G S (forestPlantedFIFOState U seed) := by
  refine ⟨by simpa [forestPlantedFIFOState,active],?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [forestPlantedFIFOState,oldActive,active] using hSeedS
  · simp [forestPlantedFIFOState,oldActive,active,disjoint_left]; tauto
  · simp [forestPlantedFIFOState]
  · simp [forestPlantedFIFOState]
  · intro x hx
    have hxU := hS hx
    simp [forestPlantedFIFOState,oldActive,active,hxU]
  · intro x
    simp [forestPlantedFIFOState]
  · simp [forestPlantedFIFOState]

theorem forest_planted_fifo_closed (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V)
    (seed : List V) (hSeed : seed.Nodup) (hSeedS : seed.toFinset⊆S) (hS : S⊆U)
    {F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (forestPlantedFIFOState U seed) ys F)
    (hEmpty : active F.queue=[]) :
    S⊆F.processed∪F.unseen ∧ NoMissed G F.processed F.unseen S ∧
    F.unseen⊆U\seed.toFinset := by
  have H := h.invariant G S (forest_planted_fifo_start G U S seed hSeed hSeedS hS)
  exact ⟨by simpa [oldActive,hEmpty] using H.2.2.2.2.2.1,H.2.2.2.2.2.2.1,
    h.unseen_subset G S⟩

theorem forest_planted_fifo_inspected_atom (G : SimpleGraph V) [DecidableRel G.Adj]
    (U S : Finset V) (seed : List V) {F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (forestPlantedFIFOState U seed) ys F)
    (hSeed : seed.toFinset⊆U) (X : Finset V) :
    seed.toFinset⊆X ∧ TrueBFSRun G X (forestPlantedFIFOState U seed) ys F ↔
      X∩(U\F.unseen)=seed.toFinset∪trueFIFOTracePositive ys := by
  let K := seed.toFinset
  let B := U\F.unseen
  let H := trueFIFOTracePositive ys
  have hFK : F.unseen⊆U\K := h.unseen_subset G S
  have hIn : K⊆B := by
    intro a ha
    exact mem_sdiff.mpr ⟨hSeed ha,fun hf=>(mem_sdiff.mp (hFK hf)).2 ha⟩
  have hHB : H⊆B\K := by
    change trueFIFOTracePositive ys ⊆ B\K
    rw [←h.positives_exact G S]
    intro a ha
    obtain ⟨_,hp⟩ := mem_inter.mp ha
    have hh := mem_sdiff.mp hp
    have hz := mem_sdiff.mp hh.1
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hz.1,hh.2⟩,hz.2⟩
  have hEq : ((U\K)\F.unseen)=B\K := by
    ext v
    simp [B]
    tauto
  rw [h.same_atom_iff G S X]
  change K⊆X ∧ X∩((U\K)\F.unseen)=H ↔ X∩B=K∪H
  rw [hEq]
  constructor
  · rintro ⟨hK,hX⟩
    ext v
    have hx := congrArg (fun A : Finset V=>v∈A) hX
    by_cases hv : v∈K
    · simp [hv,hK hv,hIn hv]
    · simpa [hv] using hx
  · intro hX
    have hx (v : V) := congrArg (fun A : Finset V=>v∈A) hX
    constructor
    · intro v hv
      exact (mem_inter.mp ((hx v).mpr (mem_union_left _ hv))).1
    · ext v
      by_cases hv : v∈K
      · have hf : v∉H := fun hh=>(mem_sdiff.mp (hHB hh)).2 hv
        simp [hv,hf]
      · simpa [hv] using hx v

theorem forest_planted_fifo_closed_atom_mass (G : SimpleGraph V) [DecidableRel G.Adj]
    (U S : Finset V) (seed : List V) {F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (forestPlantedFIFOState U seed) ys F)
    (hSeedS : seed.toFinset⊆S) (hS : S⊆U) (f : Finset V→ℝ) :
    let k := S.card
    let B := U\F.unseen
    let H := seed.toFinset∪trueFIFOTracePositive ys
    sliceMean U k (fun X=>if seed.toFinset⊆X ∧ TrueBFSRun G X (forestPlantedFIFOState U seed) ys F
      then f (X\B) else 0) =
      ((F.unseen.powersetCard (k-H.card)).card:ℝ)/(U.powersetCard k).card *
        sliceMean F.unseen (k-H.card) f := by
  classical
  let B := U\F.unseen
  let H := seed.toFinset∪trueFIFOTracePositive ys
  have hFK : F.unseen⊆U\seed.toFinset := h.unseen_subset G S
  have hF : F.unseen⊆U := hFK.trans sdiff_subset
  have hFB : U\B=F.unseen := by
    ext v
    have hv : v∈F.unseen → v∈U := fun h=>hF h
    simp only [B,mem_sdiff]
    tauto
  have hBU : B⊆U := sdiff_subset
  have hA (X : Finset V) := forest_planted_fifo_inspected_atom G U S seed h (hSeedS.trans hS) X
  have he : S∩B=H := (hA S).mp ⟨hSeedS,h⟩
  have hHB : H⊆B := he ▸ inter_subset_right
  have hH : H.card≤S.card := he ▸ card_le_card inter_subset_left
  have hR : S.card-H.card≤(U\B).card := by
    have ht := intersection_quota_batch S U B hBU
    rw [he,inter_eq_left.mpr hS] at ht
    rw [←ht]
    exact card_le_card inter_subset_right
  dsimp only
  simp_rw [hA]
  rw [sliceMean_batch U B H S.card hBU hHB hH (card_le_card hS) hR,hFB]

#print axioms forest_planted_fifo_closed_atom_mass
#print axioms forest_planted_fifo_inspected_atom
#print axioms forest_planted_fifo_closed
end
end JSP960.CriticalQuery.FixedSample
