module

public import CriticalQueryActualLateNativeCyclicJanossyClosedVeto
public import CriticalQueryTrueResidualForestNativeCorePlantedNoOtherCycle
public import CriticalQueryTrueResidualForestNativeCorePlantedSurplusClean
public import CriticalQueryActualOrdinalScriptCap
@[expose] public section

/-! The planted good atom is certified by the actual reachable-size and
surplus events, together with deterministic packet and veto budgets. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 3400000 in
theorem native_good_planted_atom_of_clean_trace
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (r n W : ℕ) (hr : r≤Fintype.card V) (K : Finset ℕ)
    (B : Finset (Finset V)) (hB : B⊆forestCoreCatalogLengths G K)
    (hPair : Set.PairwiseDisjoint (B : Set (Finset V)) id)
    (hCross : ∀ A∈B,∀ C∈B,A≠C→∀ x∈A,∀ y∈C,¬G.Adj x y)
    (S : Finset V) (hS : S.card=r) (hJ : B.biUnion id⊆S)
    (d : V) (hW : ∀x,(neighbors G x).card≤W+2)
    (hReach : (forestPlantedReachSet G S (B.biUnion id)).card≤n)
    (η ν : ℝ) (hη : ((B.biUnion id).card:ℝ)^2/r≤η) :
    let w := forestCorePacket01 B
    let T := forestCorePacketCursor r hr w
    let tape := forestPlantedEagerTape G T S n
    let F := (forestPlantedTapeEnd G T n tape).state
    (¬anyError (fun hs=>forestPlantedSurplusAnswer G (canonicalHistory G T hs)) n [] tape) →
    ((1-ν)*Real.exp (-(∑ D,forestCoreNativeActivity G K r D))≤
      sliceMean F.unseen (r-F.processed.card)
        (forestSliceNoCore ((forestCoreCatalogLengths G K).filter (fun D=>D⊆F.unseen)))) →
    ForestCoreJanossyGood G K r hr n η ν (w,tape) := by
  classical
  intro w T tape F hNo hV
  let J := B.biUnion id
  let h := finalHistory n [] tape
  have hk : r-J.card≤((univ : Finset V)\J).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    exact Nat.sub_le_sub_right hr _
  have hT : T=forestPlantedCursor J (r-J.card) hk := by
    unfold T w forestCorePacketCursor
    simp only [forest_core_packet_nonzero_01,J]
  have hStart : active T.state.queue=J.toList := by
    rw [hT]
    simp [forestPlantedCursor,forestPlantedFIFOState,active]
  have hEmpty : T.state.processed=∅ := by rw [hT];rfl
  have hInit : liveInvariant G S T.state := by
    rw [hT]
    exact forest_planted_fifo_start G univ S J.toList (nodup_toList _)
      (by rw [toList_toFinset]; exact hJ) (subset_univ _)
  have hU : T.state.unseen=(univ : Finset V)\J := by
    rw [hT]
    change univ\J.toList.toFinset=univ\J
    simp
  have hQ' : r-J.card=(S∩((univ : Finset V)\J)).card := by
    have hSX : S∩((univ : Finset V)\J)=S\J := by ext x; simp
    rw [hSX,card_sdiff_of_subset hJ,hS]
  have hQ : T.quota=(S∩T.state.unseen).card := by
    have h0 : T.quota=r-J.card := by rw [hT];rfl
    rw [hU,h0]
    exact hQ'
  have hHist : ForestPlantedEagerHistory G T S h :=
    forest_planted_eager_tape_history G T S n [] (.nil)
  have hLen : h.length=n := by simp [h,length_finalHistory_ordinal]
  have hClose : active (canonicalHistory G T h).state.queue=[] := by
    rw [hT]
    apply forest_planted_small_reach_finishes G J S hJ (r-J.card) hk hQ'
      (hT ▸ hHist)
    rw [hLen]
    exact hReach
  have hNoS : forestPlantedHistoryNoSurplus G T h :=
    forest_planted_no_surplus_history_of_tape G T n [] tape trivial hNo
  have hClean := forest_planted_no_surplus_history_induced G hTF T S hInit hQ hHist hNoS
  simp only [hClose,oldActive,List.toFinset_nil,union_empty,hStart,hEmpty,empty_union,toList_toFinset] at hClean
  have hSeed (e : V×V) (he : e∈literalInducedPairs G J) : e.1∈J.toList∧e.2∈J.toList := by
    have hh := mem_product.mp (mem_filter.mp he).1
    simpa using hh
  have hC : ∀ C∈B,forestChordlessCycleSupport G C := fun C hC=>(mem_filter.mp (hB hC)).2.2
  refine ⟨B,S,rfl,rfl,hB,hPair,hS,hJ,hClose,?_,hη,hV⟩
  exact forest_planted_clean_closed_no_other_core G T S J.toList d W hStart hEmpty
    hInit hQ hW hHist hClose (literalInducedPairs G J) hSeed hClean B (by simp [J]) hC hCross K

#print axioms native_good_planted_atom_of_clean_trace
end
end JSP960.CriticalQuery.FixedSample

