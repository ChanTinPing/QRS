module

public import CriticalQueryTrueResidualForestNativeCoreClosedCensus
public import CriticalQueryTrueResidualForestNativeCoreJanossyTV
@[expose] public section

/-! Exact factorization of a physical decorated-census atom. Seed
retention, the seeded closed tape, and the still-hidden core veto have
different sources and are kept as three factors. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestClosedCoreTape (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (seed : List V) (ys : List (Observation V)) (F : LiveState V)
    (X : Finset V) : Prop :=
  TrueBFSRun G (seed.toFinset∪X) (forestPlantedFIFOState U seed) ys F

def forestClosedCoreCensus (G : SimpleGraph V) (K : Finset ℕ)
    (C : Finset (Finset V)) (X : Finset V) : Prop :=
  ∀ D∈forestCoreCatalogLengths G K,D⊆X→D∈C

def forestClosedCoreSeedFactor (U J : Finset V) (k : ℕ) : ℝ :=
  (k.descFactorial J.card:ℝ)/(U.card.descFactorial J.card:ℝ)

set_option maxHeartbeats 2100000 in
theorem forest_closed_core_census_tape_product
    (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V)
    (seed : List V) (hSeed : seed.Nodup) (hSeedS : seed.toFinset⊆S) (hS : S⊆U)
    {F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (forestPlantedFIFOState U seed) ys F)
    (hEmpty : active F.queue=[]) (K : Finset ℕ) (C : Finset (Finset V))
    (hC : ∀ D∈forestCoreCatalogLengths G K,D⊆F.processed→D∈C)
    (hPlanted : ∀ D∈C,D⊆seed.toFinset) :
    let k := S.card
    let J := seed.toFinset
    let H := J∪trueFIFOTracePositive ys
    let Q := (forestCoreCatalogLengths G K).filter (fun D=>D⊆F.unseen)
    let trueAtom := sliceMean U k (fun X=>if J⊆X ∧
      TrueBFSRun G X (forestPlantedFIFOState U seed) ys F ∧ forestClosedCoreCensus G K C X
      then (1:ℝ) else 0)
    let plantedAtom := sliceMean (U\J) (k-J.card) (fun X=>if forestClosedCoreTape G U seed ys F X
      then (1:ℝ) else 0)
    trueAtom=forestClosedCoreSeedFactor U J k*plantedAtom*
      sliceMean F.unseen (k-H.card) (forestSliceNoCore Q) := by
  intro k J H Q trueAtom plantedAtom
  have hJ : J⊆U := hSeedS.trans hS
  have hkJ : J.card≤k := card_le_card hSeedS
  have hkU : k≤U.card := card_le_card hS
  have hAdm : k-H.card≤F.unseen.card := by
    have hmm := forest_planted_fifo_closed G U S seed hSeed hSeedS hS h hEmpty
    have hQ := h.positives_exact G S
    change S∩((U\J)\F.unseen)=trueFIFOTracePositive ys at hQ
    have hJ' : Disjoint J F.unseen := disjoint_left.mpr
      (fun x hx hF=> (mem_sdiff.mp (hmm.2.2 hF)).2 hx)
    have hEq : H=S\F.unseen := by
      unfold H
      rw [←hQ]
      ext x
      have h1 : x∈J→x∈S := fun hx=>hSeedS hx
      have h2 : x∈J→x∉F.unseen := fun hx=>fun hf=>(disjoint_left.mp hJ') hx hf
      have h3 : x∈S→x∈U := fun hx=>hS hx
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
    rw [hEq]
    have hh : k=(S\F.unseen).card+(S∩F.unseen).card := by
      rw [card_sdiff_add_card_inter]
    have h0 : (S∩F.unseen).card≤F.unseen.card := card_le_card inter_subset_right
    omega
  have hTape : sliceMean U k
      (fun X=>if J⊆X∧TrueBFSRun G X (forestPlantedFIFOState U seed) ys F then (1:ℝ) else 0)=
      forestClosedCoreSeedFactor U J k*plantedAtom := by
    unfold forestClosedCoreSeedFactor plantedAtom
    rw [←forest_true_force_sites_exact U J k hJ hkJ hkU]
    apply congrArg (sliceMean U k)
    funext X
    by_cases hX : J⊆X
    · have hUnion : J∪(X\J)=X := by rw [union_sdiff_self_eq_union,union_eq_right.mpr hX]
      have hT : forestClosedCoreTape G U seed ys F (X\J) ↔
          TrueBFSRun G X (forestPlantedFIFOState U seed) ys F := by
        unfold forestClosedCoreTape
        rw [hUnion]
      simp only [hX,true_and,ite_true,hT]
    · simp [hX]
  have hp := forest_planted_fifo_closed_atom_mass G U S seed h hSeedS hS (fun _=>(1:ℝ))
  dsimp only at hp
  change (sliceMean U k
    (fun X=>if J⊆X∧TrueBFSRun G X (forestPlantedFIFOState U seed) ys F then (1:ℝ) else 0))=
      (((F.unseen.powersetCard (k-H.card)).card:ℝ)/(U.powersetCard k).card)*
        sliceMean F.unseen (k-H.card) (fun _=>(1:ℝ)) at hp
  rw [sliceMean_one _ _ hAdm,mul_one] at hp
  have hCensus := forest_native_census_janossy_exact G U S seed hSeed hSeedS hS h hEmpty K C hC hPlanted
  dsimp only at hCensus
  have he : trueAtom=(((F.unseen.powersetCard (k-H.card)).card:ℝ)/(U.powersetCard k).card)*
      sliceMean F.unseen (k-H.card) (forestSliceNoCore Q) := by
    have hEq : trueAtom=sliceMean U k (fun X=>
      if (J⊆X∧TrueBFSRun G X (forestPlantedFIFOState U seed) ys F)∧
        (∀ D∈forestCoreCatalogLengths G K,D⊆X→D∈C)
      then (1:ℝ) else 0) := by
      unfold trueAtom
      apply congrArg (sliceMean U k)
      funext X
      by_cases hs : J⊆X∧TrueBFSRun G X (forestPlantedFIFOState U seed) ys F∧forestClosedCoreCensus G K C X
      · have hh : (J⊆X∧TrueBFSRun G X (forestPlantedFIFOState U seed) ys F)∧
            (∀ D∈forestCoreCatalogLengths G K,D⊆X→D∈C) := ⟨⟨hs.1,hs.2.1⟩,hs.2.2⟩
        simp only [ite_eq_left hs,ite_eq_left hh]
      · have hh : ¬((J⊆X∧TrueBFSRun G X (forestPlantedFIFOState U seed) ys F)∧
            (∀ D∈forestCoreCatalogLengths G K,D⊆X→D∈C)) :=
          fun h=>hs ⟨h.1.1,h.1.2,h.2⟩
        simp only [ite_eq_right hs,ite_eq_right hh]
    rw [hEq]
    exact hCensus
  rw [he,←hTape,hp]

theorem forest_closed_core_atom_lower
    (trueAtom plantAtom seedFactor hollow packetFactor : ℝ)
    (hPlant : 0≤plantAtom)
    (hExact : trueAtom=seedFactor*plantAtom*hollow)
    (η δ : ℝ) (hη : 0≤η) (hδ : 0≤δ) (hηU : η≤1)
    (w a : ℝ) (hw : 0≤w) (ha : 0≤a)
    (hPacket : packetFactor=w*a)
    (hSeed : (1-η)*w≤seedFactor)
    (hHole : (1-δ)*a≤hollow) (hH : 0≤hollow) :
    (1-(η+δ))*(packetFactor*plantAtom)≤trueAtom := by
  rw [hExact,hPacket]
  have h0 :=
    mul_le_mul_of_nonneg_right hSeed (mul_nonneg hPlant hH)
  have hPos : 0≤(1-η)*w*plantAtom :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hηU) hw) hPlant
  have h1 := mul_le_mul_of_nonneg_left hHole hPos
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hη hδ) hw) ha) hPlant
  nlinarith only [h0,h1,h2]

#print axioms forest_closed_core_census_tape_product
#print axioms forest_closed_core_atom_lower
end
end JSP960.CriticalQuery.FixedSample
