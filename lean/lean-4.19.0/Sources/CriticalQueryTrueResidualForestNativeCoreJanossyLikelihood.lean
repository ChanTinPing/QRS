module

public import CriticalQueryTrueResidualForestNativeCoreJanossyProduct
public import CriticalQueryTrueResidualForestRetentionRelative
@[expose] public section

/-! Physical lower likelihood against independent clipped Poisson cores
with the exact same conditional planted tape. The reference atom is not
an independent product of decorations after conditioning on its core. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Reference Predictable Poissonization
open scoped Classical
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem forest_disjoint_packet_seed_power
    (B : Finset I) (support : I→Finset V) (hp : B.toSet.PairwiseDisjoint support)
    (q : ℝ) :
    (∏ i∈B,q^(support i).card)=q^(B.biUnion support).card := by
  rw [prod_pow_eq_pow_sum,card_biUnion hp]

set_option maxHeartbeats 2500000 in
theorem forest_native_census_planted_poisson_lower
    (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V)
    (seed : List V) (hSeed : seed.Nodup) (hSeedS : seed.toFinset⊆S) (hS : S⊆U)
    {F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (forestPlantedFIFOState U seed) ys F)
    (hEmpty : active F.queue=[]) (K : Finset ℕ) (B : Finset I) (support : I→Finset V)
    (hPair : B.toSet.PairwiseDisjoint support) (hUnion : B.biUnion support=seed.toFinset)
    (hC : ∀ D∈forestCoreCatalogLengths G K,D⊆F.processed→D∈B.image support)
    (activity : I→ℝ) (ha : ∀ i,0≤activity i)
    (hAct : ∀ i∈B,activity i=((S.card:ℝ)/U.card)^(support i).card)
    (hk : 0<S.card) (ν : ℝ) (hν : 0≤ν)
    (hVeto : (1-ν)*Real.exp (-(∑ i,activity i)) ≤
      sliceMean F.unseen (S.card-(seed.toFinset∪trueFIFOTracePositive ys).card)
        (forestSliceNoCore ((forestCoreCatalogLengths G K).filter (fun D=>D⊆F.unseen)))) :
    let k := S.card
    let J := seed.toFinset
    let trueAtom := sliceMean U k (fun X=>if J⊆X ∧
      TrueBFSRun G X (forestPlantedFIFOState U seed) ys F ∧
        forestClosedCoreCensus G K (B.image support) X then (1:ℝ) else 0)
    let plantAtom := sliceMean (U\J) (k-J.card) (fun X=>if forestClosedCoreTape G U seed ys F X
      then (1:ℝ) else 0)
    let Batom := fun i=>if i∈B then some (1:Fin 2) else some 0
    (1-((J.card:ℝ)^2/k+ν))*
      ((piLaw (fun i=>window (activity i) (ha i) 2)).mass Batom * plantAtom)≤trueAtom := by
  intro k J trueAtom plantAtom Batom
  have hPlanted : ∀ D∈B.image support,D⊆seed.toFinset := by
    intro D hd x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    rw [←hUnion]
    exact mem_biUnion.mpr ⟨i,hi,hx⟩
  have hExact := forest_closed_core_census_tape_product G U S seed hSeed hSeedS hS h
    hEmpty K (B.image support) hC hPlanted
  dsimp only at hExact
  have hWeight : (∏ i∈B,activity i)=((k:ℝ)/U.card)^J.card := by
    calc
      (∏ i∈B,activity i)=(∏ i∈B,((k:ℝ)/U.card)^(support i).card) := prod_congr rfl hAct
      _=_ := by rw [forest_disjoint_packet_seed_power B support hPair,hUnion]
  have hPacket := forest_packet_poisson_good_atom activity ha B
  change (piLaw (fun i=>window (activity i) (ha i) 2)).mass Batom=
    Real.exp (-(∑ i,activity i))*(∏ i∈B,activity i) at hPacket
  have hPlant : 0≤plantAtom := by
    unfold plantAtom sliceMean
    positivity
  have hTrue : 0≤trueAtom := by
    unfold trueAtom sliceMean
    positivity
  let η := (J.card:ℝ)^2/k
  have hη : 0≤η := by unfold η; positivity
  by_cases hh : η≤1
  · have hR := (forest_retention_relative_bounds U.card k J.card hk
      (card_le_card hSeedS) (card_le_card hS)).1
    have hSeedL : (1-η)*((k:ℝ)/U.card)^J.card≤forestClosedCoreSeedFactor U J k := by
      unfold η forestClosedCoreSeedFactor
      rwa [mul_comm]
    have hN (X : Finset V) :
        0≤forestSliceNoCore ((forestCoreCatalogLengths G K).filter (fun D=>D⊆F.unseen)) X := by
      unfold forestSliceNoCore
      split <;> norm_num
    have hH : 0≤sliceMean F.unseen (S.card-(seed.toFinset∪trueFIFOTracePositive ys).card)
        (forestSliceNoCore ((forestCoreCatalogLengths G K).filter (fun D=>D⊆F.unseen))) := by
      unfold sliceMean
      exact div_nonneg (sum_nonneg (fun i _=>hN i)) (by positivity)
    exact forest_closed_core_atom_lower _ _ _ _ _ hPlant hExact η ν hη hν hh
      _ _ (by positivity) (by positivity) (by rw [hPacket,hWeight,mul_comm])
      hSeedL hVeto hH
  · have hCoeff : 1-(η+ν)≤0 := by linarith
    exact (mul_nonpos_of_nonpos_of_nonneg hCoeff
      (mul_nonneg (FiniteLaw.nonneg _ _) hPlant)).trans hTrue

#print axioms forest_native_census_planted_poisson_lower
end
end JSP960.CriticalQuery.FixedSample

