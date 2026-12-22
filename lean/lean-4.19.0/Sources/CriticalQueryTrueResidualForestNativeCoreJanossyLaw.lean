module

public import CriticalQueryTrueResidualForestNativeCoreJanossyTapeAtom
@[expose] public section

/-! The compared laws use the literal sampled catalogue and the finite
eager tape in true and planted worlds. A lower likelihood on the good
atoms is sufficient; no claim of conditional independence is required. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev ForestCorePacket (V : Type*) := Finset V→Option (Fin 2)

def forestCorePacketNonzero (w : ForestCorePacket V) : Finset (Finset V) :=
  univ.filter fun C=>w C≠some 0

def forestCorePacket01 (B : Finset (Finset V)) : ForestCorePacket V :=
  fun C=>if C∈B then some 1 else some 0

def forestCorePacketRead (G : SimpleGraph V) (K : Finset ℕ) (S : Finset V) :
    ForestCorePacket V :=
  forestCorePacket01 ((forestCoreCatalogLengths G K).filter fun C=>C⊆S)

theorem forest_core_packet_nonzero_01 (B : Finset (Finset V)) :
    forestCorePacketNonzero (forestCorePacket01 B)=B := by
  ext C
  by_cases h : C∈B <;> simp [forestCorePacketNonzero,forestCorePacket01,h]

theorem forest_core_packet_nonzero_read (G : SimpleGraph V) (K : Finset ℕ) (S : Finset V) :
    forestCorePacketNonzero (forestCorePacketRead G K S)=
      (forestCoreCatalogLengths G K).filter (fun F=>F⊆S) :=
  forest_core_packet_nonzero_01 _

theorem forest_core_packet_read_iff (G : SimpleGraph V) (K : Finset ℕ)
    (S : Finset V) (B : Finset (Finset V)) (hB : B⊆forestCoreCatalogLengths G K) :
    forestCorePacketRead G K S=forestCorePacket01 B ↔
      B.biUnion id⊆S ∧ forestClosedCoreCensus G K B S := by
  constructor
  · intro he
    have hh := congrArg forestCorePacketNonzero he
    rw [forest_core_packet_nonzero_read,forest_core_packet_nonzero_01] at hh
    constructor
    · intro x hx
      obtain ⟨C,hC,hx⟩ := mem_biUnion.mp hx
      have hu : C∈(forestCoreCatalogLengths G K).filter (fun F=>F⊆S) := hh.symm ▸ hC
      exact (mem_filter.mp hu).2 hx
    · intro D hD hDS
      exact hh ▸ mem_filter.mpr ⟨hD,hDS⟩
  · rintro ⟨hS,hC⟩
    unfold forestCorePacketRead
    apply congrArg forestCorePacket01
    ext D
    simp only [mem_filter]
    refine ⟨fun h=>hC _ h.1 h.2,fun h=>⟨hB h,?_⟩⟩
    intro x hx
    exact hS (mem_biUnion.mpr ⟨D,h,hx⟩)

def forestCorePacketCursor (k : ℕ) (hk : k≤Fintype.card V)
    (w : ForestCorePacket V) : CanonicalCursor V :=
  let J := (forestCorePacketNonzero w).biUnion id
  forestPlantedCursor J (k-J.card) (by
    rw [card_sdiff_of_subset (subset_univ J),card_univ]
    omega)

def forestCoreActualDecoratedTapeLaw
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset ℕ) (k : ℕ)
    (hk : k≤Fintype.card V) (n : ℕ) :
    FiniteLaw (ForestCorePacket V×Path (Arrival (V:=V)) n) :=
  mapLaw (retainedSliceLaw (univ : Finset V) k (by simpa using hk)) (fun S=>
    let w := forestCorePacketRead G K S
    (w,forestPlantedEagerTape G (forestCorePacketCursor k hk w) S n))

def forestCorePlantedDecoratedTapeLaw (G : SimpleGraph V) [DecidableRel G.Adj]
    (activity : Finset V→ℝ) (ha : ∀ F,0≤activity F) (k : ℕ) (hk : k≤Fintype.card V) (n : ℕ) :
    FiniteLaw (ForestCorePacket V×Path (Arrival (V:=V)) n) :=
  join (piLaw (fun F=>window (activity F) (ha F) 2))
    (fun w=>pathLaw (trueComponentKernel G (forestCorePacketCursor k hk w)) [] n)

theorem forest_core_tape_single_atom {A : Type*} [Fintype A] [DecidableEq A]
    (U : Finset V) (k : ℕ) (hk : k≤U.card) (f : Finset V→A) (a : A) :
    (mapLaw (retainedSliceLaw U k hk) f).mass a=
      sliceMean U k (fun X=>if f X=a then (1:ℝ) else 0) := by
  rw [←pathMean_sliceLaw U k hk]
  unfold pathMean mapLaw pushMass
  simp only [mul_ite,mul_one,mul_zero]

theorem forest_core_planted_conditional_atom (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (n : ℕ) (w : Path (Arrival (V:=V)) n) :
    (pathLaw (trueComponentKernel G T) [] n).mass w=
      sliceMean T.state.unseen T.quota (fun X=>if forestPlantedEagerTape G T X n=w then (1:ℝ) else 0) := by
  rw [←forest_planted_eager_full_law]
  exact forest_core_tape_single_atom _ _ _ _ _

set_option maxHeartbeats 3000000 in
theorem forest_core_literal_eager_janossy_atom
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset ℕ)
    (k : ℕ) (hk : k≤Fintype.card V) (n : ℕ)
    (B : Finset (Finset V)) (hB : B⊆forestCoreCatalogLengths G K)
    (S : Finset V) (hS : S.card=k) (hSeedS : B.biUnion id⊆S)
    (hClosed : active (forestPlantedTapeEnd G (forestCorePacketCursor k hk (forestCorePacket01 B))
      n (forestPlantedEagerTape G (forestCorePacketCursor k hk (forestCorePacket01 B)) S n)).state.queue=[])
    (hC : ∀ D∈forestCoreCatalogLengths G K,D⊆(forestPlantedTapeEnd G
      (forestCorePacketCursor k hk (forestCorePacket01 B)) n
      (forestPlantedEagerTape G (forestCorePacketCursor k hk (forestCorePacket01 B)) S n)).state.processed→D∈B) :
    let J := B.biUnion id
    let v := forestCorePacket01 B
    let T := forestCorePacketCursor k hk v
    let tape := forestPlantedEagerTape G T S n
    let F := (forestPlantedTapeEnd G T n tape).state
    let Q := (forestCoreCatalogLengths G K).filter (fun D=>D⊆F.unseen)
    (forestCoreActualDecoratedTapeLaw G K k hk n).mass (v,tape)=
      forestClosedCoreSeedFactor (univ : Finset V) J k*
        (pathLaw (trueComponentKernel G T) [] n).mass tape*
        sliceMean F.unseen (k-F.processed.card) (forestSliceNoCore Q) := by
  classical
  intro J v T tape F Q
  have hT : T=forestPlantedCursor J (k-J.card) (by
      rw [card_sdiff_of_subset (subset_univ J),card_univ];omega) := by
    unfold T v forestCorePacketCursor
    simp only [forest_core_packet_nonzero_01]
    rfl
  have hSt : T.state=forestPlantedFIFOState (univ : Finset V) J.toList := by
    rw [hT]; rfl
  have hU : T.state.unseen=(univ : Finset V)\J := by simp [hSt,forestPlantedFIFOState]
  have hQuota : T.quota=k-J.card := by rw [hT]; rfl
  have hProc : T.state.processed=∅ := by simp [hSt,forestPlantedFIFOState]
  have hJ (S' : Finset V) (hS' : J⊆S') : S'∩T.state.unseen=S'\J := by
    rw [hU]
    ext x
    simp only [mem_inter,mem_sdiff,mem_univ,true_and]
  have hInit (X : Finset V) (hX : J⊆X) : liveInvariant G X T.state := by
    rw [hSt]
    exact forest_planted_fifo_start G _ X _ (nodup_toList J) (by simpa using hX) (subset_univ X)
  have hQua (X : Finset V) (hX : J⊆X) (hXk : X.card=k) :
      T.quota=(X∩T.state.unseen).card := by rw [hQuota,hJ X hX,card_sdiff_of_subset hX,hXk]
  have hS' : J⊆S := hSeedS
  have hIs := hInit S hS'
  have hqs := hQua S hS' hS
  obtain ⟨⟨ys,hRun,_,_⟩,_,_⟩ := forest_planted_eager_legal_run G T S hIs hqs (fun _=>0) n
  change TrueBFSRun G S T.state ys F at hRun
  change active F.queue=[] at hClosed
  have hxEnd : (forestPlantedTapeEnd G T n (forestPlantedEagerTape G T S n)).state=F := rfl
  have hh (X : Finset V) (hX : J⊆X) (hXk : X.card=k) :
      forestPlantedEagerTape G T X n=tape ↔ TrueBFSRun G X T.state ys F :=
    forest_planted_closed_eager_tape_iff_run G T S X hIs (hInit X hX)
      (by rw [hProc]; exact empty_subset _) (by rw [hProc]; exact empty_subset _)
      hqs (hQua X hX hXk) n hxEnd hClosed hRun
  have hp := forest_planted_closed_processed_exact G F S (hRun.invariant G S hIs)
    (forest_true_run_processed_subset G S hRun hIs (by rw [hProc]; exact empty_subset _))
    hClosed
  have hPos : J∪trueFIFOTracePositive ys=F.processed := by
    rw [←hRun.positives_exact G S,hU,hp]
    ext x
    have hj : x∈J→x∉F.unseen := fun hx hf=>(mem_sdiff.mp (hU ▸ hRun.unseen_subset G S hf)).2 hx
    simp only [mem_union,mem_inter,mem_sdiff,mem_univ,true_and]
    have hs : x∈J→x∈S := fun h=>hS' h
    tauto
  have hActual :
      (forestCoreActualDecoratedTapeLaw G K k hk n).mass (v,tape)=
      sliceMean (univ : Finset V) k (fun X=>if J⊆X ∧ TrueBFSRun G X T.state ys F ∧
        forestClosedCoreCensus G K B X then (1:ℝ) else 0) := by
    unfold forestCoreActualDecoratedTapeLaw
    rw [forest_core_tape_single_atom]
    unfold sliceMean
    congr 1
    apply sum_congr rfl
    intro X hX
    have hxk := (mem_powersetCard.mp hX).2
    have hPack := forest_core_packet_read_iff G K X B hB
    have he :
        (forestCorePacketRead G K X,
          forestPlantedEagerTape G (forestCorePacketCursor k hk (forestCorePacketRead G K X)) X n)=(v,tape) ↔
          J⊆X ∧ TrueBFSRun G X T.state ys F ∧ forestClosedCoreCensus G K B X := by
      constructor
      · intro he
        have he1 : forestCorePacketRead G K X=v := congrArg Prod.fst he
        have he2 := congrArg Prod.snd he
        change _=tape at he2
        rw [he1] at he2
        have hn := hPack.mp he1
        exact ⟨hn.1,(hh X hn.1 hxk).mp he2,hn.2⟩
      · rintro ⟨hX,hRun,hCX⟩
        have hA : forestCorePacketRead G K X=v := hPack.mpr ⟨hX,hCX⟩
        rw [hA,(hh X hX hxk).mpr hRun]
    dsimp only
    by_cases hY : J⊆X ∧ TrueBFSRun G X T.state ys F ∧ forestClosedCoreCensus G K B X
    · rw [ite_eq_left hY,ite_eq_left (he.mpr hY)]
    · rw [ite_eq_right hY,ite_eq_right (fun hh=>hY (he.mp hh))]
  have hPlant :
      (pathLaw (trueComponentKernel G T) [] n).mass tape=
      sliceMean ((univ : Finset V)\J) (k-J.card)
        (fun X=>if forestClosedCoreTape G univ J.toList ys F X then (1:ℝ) else 0) := by
    rw [forest_core_planted_conditional_atom,hU,hQuota]
    unfold sliceMean
    congr 1
    apply sum_congr rfl
    intro X hx
    obtain ⟨hX,hCard⟩ := mem_powersetCard.mp hx
    have hJX : Disjoint J X := disjoint_left.mpr (fun x hx hz=>(mem_sdiff.mp (hX hz)).2 hx)
    have hXX : (J∪X).card=k := by rw [card_union_of_disjoint hJX,hCard]; have hh:=card_le_card hS'; omega
    have hXS : (J∪X)∩T.state.unseen=X := by
      rw [hU]
      ext x
      have hd : x∈X→x∉J := fun hx=>(mem_sdiff.mp (hX hx)).2
      simp only [mem_union,mem_inter,mem_sdiff,mem_univ,true_and]
      tauto
    have hTape := forest_planted_eager_unseen G T X (J∪X) (by rw [hXS,hU,inter_eq_left.mpr hX]) n
    have he := hh (J∪X) subset_union_left hXX
    rw [←hTape] at he
    have he' : forestPlantedEagerTape G T X n=tape↔forestClosedCoreTape G univ J.toList ys F X := by
      unfold forestClosedCoreTape
      simpa only [hSt,toList_toFinset] using he
    dsimp only
    by_cases hp : forestPlantedEagerTape G T X n=tape
    · rw [ite_eq_left hp,ite_eq_left (he'.mp hp)]
    · rw [ite_eq_right hp,ite_eq_right (fun h=>hp (he'.mpr h))]
  have hRun' : TrueBFSRun G S (forestPlantedFIFOState univ J.toList) ys F := hSt ▸ hRun
  have hRe := forest_closed_core_census_tape_product G univ S J.toList (nodup_toList J)
    (by simpa using hS') (subset_univ S) hRun' hClosed K B hC
    (fun D hD x hx=>by rw [toList_toFinset]; exact mem_biUnion.mpr ⟨D,hD,hx⟩)
  dsimp only at hRe
  rw [hS,toList_toFinset,hPos] at hRe
  rw [hActual,hPlant,hSt]
  exact hRe

#print axioms forest_core_literal_eager_janossy_atom
end
end JSP960.CriticalQuery.FixedSample

