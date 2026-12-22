module

public import CriticalQueryActualLateNativeCyclicKeyFromEager
public import CriticalQueryActualLateNativeCyclicKeyAdjacency
public import CriticalQueryTrueResidualForestNativeCorePlantedLabelledReadout
@[expose] public section

/-! The physical processed block can be relabelled using only its tape.
Uniform placement in the original sample labels is independent of
the still-unseen retained set once the tape is fixed. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem native_ordinal_sample_push_back_pairs
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (k : ℕ) (d : V) (hH : H.card=k) :
    (nativeOrdinalSamplePairs G k d H).image
      (Prod.map (Subtype.val ∘ nativeSampleEquiv H d k hH)
        (Subtype.val ∘ nativeSampleEquiv H d k hH))=literalInducedPairs G H := by
  let f : Fin k→V := Subtype.val ∘ nativeSampleEquiv H d k hH
  ext e
  constructor
  · intro he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp ha).2
  · intro he
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp he).1
    let σ := nativeSampleEquiv H d k hH
    let a : Fin k := σ.symm ⟨e.1,ha⟩
    let b : Fin k := σ.symm ⟨e.2,hb⟩
    have h1 : f a=e.1 := congrArg Subtype.val (σ.apply_symm_apply ⟨e.1,ha⟩)
    have h2 : f b=e.2 := congrArg Subtype.val (σ.apply_symm_apply ⟨e.2,hb⟩)
    have he2 : Prod.map f f (a,b)=e := Prod.ext h1 h2
    refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,?_⟩,he2⟩
    change Prod.map f f (a,b)∈literalInducedPairs G H
    rwa [he2]

theorem native_labelled_closed_block_same_placement
    (G : SimpleGraph V) [DecidableRel G.Adj] (S H : Finset V) (r : ℕ) (d : V)
    (hS : S.card=r) (hH : H⊆S) :
    let hR : H.card≤r := hS ▸ card_le_card hH
    uniformlyRelabelPairs (readEnumerationPairs (Subtype.val ∘ nativeSampleEquiv S d r hS)
      (literalInducedPairs G H))=
    uniformlyRelabelPairs ((nativeOrdinalSamplePairs G H.card d H).image
      (Prod.map (Fin.castLE hR) (Fin.castLE hR))) := by
  intro hR
  classical
  let P := nativeOrdinalSamplePairs G H.card d H
  let f : Fin H.card→V := Subtype.val ∘ nativeSampleEquiv H d H.card rfl
  let : Nonempty (Fin H.card↪Fin r) := ⟨Fin.castLEEmb hR⟩
  have hF : ∀ i,f i∈H := fun i=>(nativeSampleEquiv H d H.card rfl i).property
  have hf : Function.Injective f := Subtype.val_injective.comp (nativeSampleEquiv H d H.card rfl).injective
  have hE := native_ordinal_sample_push_back_pairs G H H.card d rfl
  rw [forest_clean_labelled_kernel_of_enumerated_core G S H r H.card d hS hH f hf hF P hE]
  exact (forest_uniform_label_decoration_placement P (Fin.castLEEmb hR)).symm

def nativeCyclicTapeKeyPlacement
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hr : r≤Fintype.card V) (d : V) (n : ℕ)
    (z : ForestCorePacket V×Path (Arrival (V:=V)) n) : FiniteLaw (NativeLabelledCycleBlock r) :=
  let T := forestCorePacketCursor r hr z.1
  let H := (forestPlantedTapeEnd G T n z.2).state.processed
  if hR : H.card≤r then
    mapLaw (uniformlyRelabelPairs ((nativeOrdinalSamplePairs G H.card d H).image
      (Prod.map (Fin.castLE hR) (Fin.castLE hR)))) (nativeCycleKeyFromPairs r)
  else mapLaw (uniformlyRelabelPairs (∅ : Finset (Fin r×Fin r))) (nativeCycleKeyFromPairs r)

theorem native_key_of_uniform_ordinal_sample
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset ℕ) (S : Finset V) (d : V)
    (r : ℕ) (hS : S.card=r) (hr : r≤Fintype.card V) (n : ℕ)
    (hClose : active (forestPlantedTapeEnd G (forestCorePacketCursor r hr (forestCorePacketRead G K S))
      n (forestPlantedEagerTape G (forestCorePacketCursor r hr (forestCorePacketRead G K S)) S n)).state.queue=[]) :
    let w := forestCorePacketRead G K S
    let T := forestCorePacketCursor r hr w
    let tape := forestPlantedEagerTape G T S n
    mapLaw (uniformlyRelabelPairs (nativeOrdinalSamplePairs G r d S)) (nativeLabelledCycleKey r K)=
      nativeCyclicTapeKeyPlacement G r hr d n (w,tape) := by
  classical
  intro w T tape
  let H := (forestPlantedTapeEnd G T n tape).state.processed
  have hP : H⊆S := by
    let J := forestPhysicalCoreSeed G K S
    have hJT : (forestCorePacketNonzero w).biUnion id=J := by
      unfold w
      rw [forest_core_packet_nonzero_read]
      rfl
    have hJ := forest_physical_core_seed_subset G K S
    have hT : T=forestPlantedCursor J (r-J.card) (by
      rw [card_sdiff_of_subset (subset_univ J),card_univ];omega) := by
      unfold T forestCorePacketCursor
      simp only [hJT]
    have hSt : T.state=forestPlantedFIFOState (univ : Finset V) J.toList := by rw [hT]; rfl
    have hI : liveInvariant G S T.state := by
      rw [hSt]
      exact forest_planted_fifo_start G _ _ _ (nodup_toList _) (by simpa using hJ) (subset_univ _)
    have hQ : T.quota=(S∩T.state.unseen).card := by
      rw [hT]
      have hE : S∩((univ : Finset V)\J)=S\J := by ext x; simp
      change r-J.card=(S∩((univ : Finset V)\J.toList.toFinset)).card
      rw [toList_toFinset,hE,card_sdiff_of_subset hJ,hS]
    obtain ⟨⟨ys,hRun,_,_⟩,_,_⟩ := forest_planted_eager_legal_run G T S hI hQ (fun _=>0) n
    exact forest_true_run_processed_subset G S hRun hI (by rw [hSt]; simp [forestPlantedFIFOState])
  have hC : H.card≤r := hS ▸ card_le_card hP
  have hKey := native_cyclic_key_closed_eager_ordinal G K S d r hS hr n hClose
  dsimp only at hKey
  let E := nativeOrdinalSamplePairs G r d S
  have hA : (nativeLabelledCycleKey r K E).2=
      readEnumerationPairs (Subtype.val ∘ nativeSampleEquiv S d r hS) (literalInducedPairs G H) :=
    congrArg Prod.snd hKey
  have hp (e : Equiv.Perm (Fin r)) :
      nativeLabelledCycleKey r K (E.image (Prod.map e e))=
      nativeCycleKeyFromPairs r (((nativeLabelledCycleKey r K E).2).image (Prod.map e e)) := by
    rw [←native_cycle_key_edges_relabel]
    exact (native_cycle_key_vertices_exact _ _ _).symm
  have hLaw : mapLaw (uniformlyRelabelPairs E) (nativeLabelledCycleKey r K)=
      mapLaw (uniformlyRelabelPairs (nativeLabelledCycleKey r K E).2) (nativeCycleKeyFromPairs r) := by
    unfold uniformlyRelabelPairs
    rw [map_comp_law,map_comp_law]
    congr 1
    funext e
    exact hp e
  change mapLaw (uniformlyRelabelPairs E) (nativeLabelledCycleKey r K)=_
  rw [hLaw,hA,native_labelled_closed_block_same_placement G S H r d hS hP]
  unfold nativeCyclicTapeKeyPlacement
  dsimp only
  rw [dite_eq_left hC]

#print axioms native_labelled_closed_block_same_placement
#print axioms native_key_of_uniform_ordinal_sample
end
end JSP960.CriticalQuery.FixedSample

