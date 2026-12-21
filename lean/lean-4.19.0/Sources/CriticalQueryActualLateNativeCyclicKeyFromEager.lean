module

public import CriticalQueryActualLateNativeCyclicKeyTransport
public import CriticalQueryTrueResidualForestNativeCoreJanossyLaw
@[expose] public section

/-! Exact deterministic link from the canonical uniform retained sample
and a finished true catalogue-seeded eager tape to the cyclic key.
The tape is allowed to have surplus edges; only exhaustion of the
seeded FIFO is needed. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem native_reachable_stays_closed {X : Type*} (G : SimpleGraph X) (P : Set X)
    (hc : ∀ x∈P,∀ y,G.Adj x y→y∈P) {x y : X} (w : G.Reachable x y) (hx : x∈P) :
    y∈P := by
  obtain ⟨p⟩ := w
  induction p with
  | nil => exact hx
  | @cons x z y e p ih => exact ih (hc x hx z e)

omit [Fintype V] in
theorem forest_planted_closed_exact_reach
    (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) (seed : List V)
    (hSeed : seed.Nodup) (hS : S⊆U) (hSeedS : seed.toFinset⊆S)
    {F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (forestPlantedFIFOState U seed) ys F)
    (hNo : ∀ x,.restart x∉ys) (hClose : active F.queue=[]) :
    ∀ z,z∈F.processed ↔ forestSeedReachable G S seed.toFinset z := by
  have hI := forest_planted_fifo_start G U S seed hSeed hSeedS hS
  have hInv := h.invariant G S hI
  have hP := forest_true_run_processed_subset G S h hI (by simp [forestPlantedFIFOState])
  have hProc := forest_planted_closed_processed_exact G F S hInv hP hClose
  obtain ⟨hCover,hMiss,hU⟩ := forest_planted_fifo_closed G U S seed hSeed hSeedS hS h hClose
  have hR := (forest_seeded_fifo_reachability G U S seed hSeedS h hNo).1
  intro z
  constructor
  · intro hz
    exact hR _ (mem_union_left _ hz)
  · rintro ⟨x,y,hx,hy,hr⟩
    let P := {x : S | x.val∈F.processed}
    have hX : x∈P := by
      change x.val∈F.processed
      rw [hProc]
      exact mem_sdiff.mpr ⟨x.property,fun hh=>(mem_sdiff.mp (hU hh)).2 hx⟩
    have hCc (a : S) (ha : a∈P) (b : S) (haB : (G.induce (S : Set V)).Adj a b) : b∈P := by
      change b.val∈F.processed
      rcases mem_union.mp (hCover b.property) with hB|hB
      · exact hB
      · exact (hMiss a.val ha b.val (mem_inter.mpr ⟨b.property,hB⟩) haB).elim
    exact hy ▸ native_reachable_stays_closed _ P hCc hr hX

set_option maxHeartbeats 2600000 in
theorem native_cyclic_key_closed_eager_ordinal
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset ℕ) (S : Finset V) (d : V)
    (k : ℕ) (hS : S.card=k) (hk : k≤Fintype.card V) (n : ℕ)
    (hClose : active (forestPlantedTapeEnd G (forestCorePacketCursor k hk (forestCorePacketRead G K S))
      n (forestPlantedEagerTape G (forestCorePacketCursor k hk (forestCorePacketRead G K S)) S n)).state.queue=[]) :
    let T := forestCorePacketCursor k hk (forestCorePacketRead G K S)
    let F := (forestPlantedTapeEnd G T n (forestPlantedEagerTape G T S n)).state
    let e := Subtype.val ∘ nativeSampleEquiv S d k hS
    nativeLabelledCycleKey k K (nativeOrdinalSamplePairs G k d S)=
      (univ.filter (fun i=>e i∈F.processed),
        readEnumerationPairs e (literalInducedPairs G F.processed)) := by
  classical
  intro T F e
  let J := forestPhysicalCoreSeed G K S
  have hJ := forest_physical_core_seed_subset G K S
  have hJ' : (forestCorePacketNonzero (forestCorePacketRead G K S)).biUnion id=J := by
    rw [forest_core_packet_nonzero_read]
    rfl
  have hT : T=forestPlantedCursor J (k-J.card) (by rw [card_sdiff (subset_univ J),card_univ];omega) := by
    unfold T forestCorePacketCursor
    simp only [hJ']
  have hSt : T.state=forestPlantedFIFOState (univ : Finset V) J.toList := by rw [hT]; rfl
  have hI : liveInvariant G S T.state := by
    rw [hSt]
    exact forest_planted_fifo_start G _ _ _ (nodup_toList _) (by simpa using hJ) (subset_univ _)
  have hQ : T.quota=(S∩T.state.unseen).card := by
    rw [hT]
    have hE : S∩((univ : Finset V)\J)=S\J := by ext x; simp [and_assoc]
    change k-J.card=(S∩((univ : Finset V)\J.toList.toFinset)).card
    rw [toList_toFinset,hE,card_sdiff hJ,hS]
  obtain ⟨⟨ys,hRun,hNo,_⟩,_,_⟩ := forest_planted_eager_legal_run G T S hI hQ (fun _=>0) n
  change TrueBFSRun G S T.state ys F at hRun
  have hP : F.processed⊆S := forest_true_run_processed_subset G S hRun hI (by rw [hSt]; simp [forestPlantedFIFOState])
  rw [hSt] at hRun
  change active F.queue=[] at hClose
  have hex := forest_planted_closed_exact_reach G univ S J.toList (nodup_toList _)
    (subset_univ _) (by simpa using hJ) hRun hNo hClose
  simp only [toList_toFinset] at hex
  have hx (i : Fin k) : i∈nativeReachFromCatalog k K (nativeOrdinalSamplePairs G k d S) ↔
      e i∈F.processed :=
    (native_catalog_reach_on_sample G S d k hS K i).trans (hex _).symm
  apply Prod.ext
  · ext x
    change x∈nativeReachFromCatalog k K (nativeOrdinalSamplePairs G k d S)↔
      x∈univ.filter (fun i=>e i∈F.processed)
    simpa only [mem_filter,mem_univ,true_and] using hx x
  · ext x
    change x∈(nativeOrdinalSamplePairs G k d S).filter (fun z=>
      z.1∈nativeReachFromCatalog k K (nativeOrdinalSamplePairs G k d S)∧
      z.2∈nativeReachFromCatalog k K (nativeOrdinalSamplePairs G k d S))↔
        x∈readEnumerationPairs e (literalInducedPairs G F.processed)
    rw [mem_filter,hx,hx]
    have hE : nativeOrdinalSamplePairs G k d S=readEnumerationPairs e (literalInducedPairs G S) := rfl
    rw [hE]
    simp only [readEnumerationPairs,literalInducedPairs,mem_filter,mem_product,mem_univ,true_and,Prod.map_apply]
    have h1 : e x.1∈F.processed→e x.1∈S := fun h=>hP h
    have h2 : e x.2∈F.processed→e x.2∈S := fun h=>hP h
    tauto

#print axioms native_cyclic_key_closed_eager_ordinal
end
end JSP960.CriticalQuery.FixedSample

