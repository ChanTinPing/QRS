module

public import CriticalQueryTrueResidualForestNativeCoreJanossyLaw
@[expose] public section

/-! A finite strict comparison of the physical cyclic-census/tape law
to independently sampled cores and the same seeded tape. Its error
is an explicit multiplicative debt plus bad probability *only under
the planted law*. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestCoreNativeActivity (G : SimpleGraph V) (K : Finset ℕ) (k : ℕ) (D : Finset V) : ℝ :=
  if D∈forestCoreCatalogLengths G K then ((k:ℝ)/Fintype.card V)^D.card else 0

theorem forest_core_native_activity_nonneg (G : SimpleGraph V) (K : Finset ℕ) (k : ℕ)
    (D : Finset V) : 0≤forestCoreNativeActivity G K k D := by
  unfold forestCoreNativeActivity
  split <;> positivity

theorem forest_core_native_activity_sum (G : SimpleGraph V) (K : Finset ℕ) (k : ℕ) :
    (∑ D,forestCoreNativeActivity G K k D)=
      ∑ D∈forestCoreCatalogLengths G K,((k:ℝ)/Fintype.card V)^D.card := by
  unfold forestCoreNativeActivity
  rw [←sum_filter]
  congr 1
  ext x
  simp

def ForestCoreJanossyGood (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset ℕ)
    (k : ℕ) (hk : k≤Fintype.card V) (n : ℕ) (η ν : ℝ)
    (z : ForestCorePacket V×Path (Arrival (V:=V)) n) : Prop :=
  ∃ B : Finset (Finset V), (∃ S : Finset V,
    let J := B.biUnion id
    let T := forestCorePacketCursor k hk z.1
    let F := (forestPlantedTapeEnd G T n z.2).state
    z.1=forestCorePacket01 B ∧
    z.2=forestPlantedEagerTape G T S n ∧
    B⊆forestCoreCatalogLengths G K ∧ Set.PairwiseDisjoint (B : Set (Finset V)) id ∧
    S.card=k ∧ J⊆S ∧ active F.queue=[] ∧
    (∀ D∈forestCoreCatalogLengths G K,D⊆F.processed→D∈B) ∧
    (J.card:ℝ)^2/k≤η ∧
    (1-ν)*Real.exp (-(∑ D,forestCoreNativeActivity G K k D))≤
      sliceMean F.unseen (k-F.processed.card)
        (forestSliceNoCore ((forestCoreCatalogLengths G K).filter (fun D=>D⊆F.unseen))))

set_option maxHeartbeats 2500000 in
theorem forest_core_literal_decorated_census_good_atom
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset ℕ)
    (k : ℕ) (hk : k≤Fintype.card V) (hk0 : 0<k) (n : ℕ)
    (η ν : ℝ) (hη : 0≤η) (hη1 : η≤1) (hν : 0≤ν) :
    let P := forestCoreActualDecoratedTapeLaw G K k hk n
    let Q := forestCorePlantedDecoratedTapeLaw G (forestCoreNativeActivity G K k)
      (forest_core_native_activity_nonneg G K k) k hk n
    let good := ForestCoreJanossyGood G K k hk n η ν
    ∀ z,good z→(1-(η+ν))*Q.mass z≤P.mass z := by
  classical
  intro P Q good z hz
  obtain ⟨B,S,hZ1,hZ2,hB,hPair,hCard,hSeed,hClose,hC,hRetention,hVeto⟩ := hz
  let v := forestCorePacket01 B
  let T := forestCorePacketCursor k hk v
  let tape := forestPlantedEagerTape G T S n
  let F := (forestPlantedTapeEnd G T n tape).state
  let J := B.biUnion id
  have hZ : z=(v,tape) := Prod.ext hZ1 (by rw [hZ2,hZ1])
  have hv (H : CanonicalCursor V→Path (Arrival (V:=V)) n→Prop) :
      H (forestCorePacketCursor k hk z.1) z.2↔H T tape := by rw [hZ]
  have hClose' : active F.queue=[] := (hv (fun T w=>active (forestPlantedTapeEnd G T n w).state.queue=[])).mp hClose
  have hC' : ∀ D∈forestCoreCatalogLengths G K,D⊆F.processed→D∈B :=
    (hv (fun T w=>∀ D∈forestCoreCatalogLengths G K,
      D⊆(forestPlantedTapeEnd G T n w).state.processed→D∈B)).mp hC
  let hollow := sliceMean F.unseen (k-F.processed.card)
    (forestSliceNoCore ((forestCoreCatalogLengths G K).filter (fun D=>D⊆F.unseen)))
  let a := fun D : Finset V=>forestCoreNativeActivity G K k D
  have ha := forest_core_native_activity_nonneg G K k
  let A := Real.exp (-(∑ D,a D))
  have hVeto' : (1-ν)*A≤hollow := (hv (fun T w=>
      let H := (forestPlantedTapeEnd G T n w).state
      (1-ν)*A≤sliceMean H.unseen (k-H.processed.card)
        (forestSliceNoCore ((forestCoreCatalogLengths G K).filter (fun D=>D⊆H.unseen))))).mp hVeto
  have hH : 0≤hollow := by
    unfold hollow sliceMean
    apply div_nonneg _ (by positivity)
    exact sum_nonneg (fun X _=>by unfold forestSliceNoCore; split <;> positivity)
  rw [hZ]
  let p := (pathLaw (trueComponentKernel G T) [] n).mass tape
  have hP : P.mass (v,tape)=forestClosedCoreSeedFactor (univ : Finset V) J k*p*hollow := by
    exact forest_core_literal_eager_janossy_atom G K k hk n B hB S hCard hSeed hClose' hC'
  have hA (D : Finset V) (hD : D∈B) : a D=((k:ℝ)/Fintype.card V)^D.card := by
    unfold a forestCoreNativeActivity
    rw [ite_eq_left (hB hD)]
  have hProd : (∏ D∈B,a D)=((k:ℝ)/Fintype.card V)^J.card :=
    (prod_congr rfl hA).trans (forest_disjoint_packet_seed_power B id hPair _)
  have hPacket := forest_packet_poisson_good_atom a ha B
  change (piLaw (fun D=>window (a D) (ha D) 2)).mass v=A*(∏ D∈B,a D) at hPacket
  let w := ((k:ℝ)/Fintype.card V)^J.card
  have hw : 0≤w := by unfold w; positivity
  have hTemp := (forest_retention_relative_bounds (Fintype.card V) k J.card hk0
    (hCard ▸ card_le_card (show J⊆S from hSeed)) hk).1
  have hRetain : (1-η)*w≤forestClosedCoreSeedFactor (univ : Finset V) J k := by
    unfold forestClosedCoreSeedFactor
    rw [card_univ]
    have h := mul_le_mul_of_nonneg_right (sub_le_sub_left hRetention 1) hw
    rw [mul_comm (1-(J.card:ℝ)^2/k) w] at h
    exact h.trans hTemp
  change (1-(η+ν))*((piLaw (fun D=>window (a D) (ha D) 2)).mass v*p)≤P.mass (v,tape)
  exact forest_closed_core_atom_lower _ p _ hollow _ ((pathLaw _ [] n).nonneg tape)
    hP η ν hη hν hη1 w A hw (by positivity) (by rw [hPacket,hProd,mul_comm]) hRetain hVeto' hH

theorem forest_core_literal_decorated_census_tv
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset ℕ)
    (k : ℕ) (hk : k≤Fintype.card V) (hk0 : 0<k) (n : ℕ)
    (η ν : ℝ) (hη : 0≤η) (hη1 : η≤1) (hν : 0≤ν) :
    let P := forestCoreActualDecoratedTapeLaw G K k hk n
    let Q := forestCorePlantedDecoratedTapeLaw G (forestCoreNativeActivity G K k)
      (forest_core_native_activity_nonneg G K k) k hk n
    let good := ForestCoreJanossyGood G K k hk n η ν
    EventTVBound P.mass Q.mass (η+ν+failMass Q good) := by
  intro P Q good
  exact eventTV_of_lower_likelihood_on_plant P Q good (η+ν) (add_nonneg hη hν)
    (forest_core_literal_decorated_census_good_atom G K k hk hk0 n η ν hη hη1 hν)

#print axioms forest_core_literal_decorated_census_good_atom
#print axioms forest_core_literal_decorated_census_tv
end
end JSP960.CriticalQuery.FixedSample

