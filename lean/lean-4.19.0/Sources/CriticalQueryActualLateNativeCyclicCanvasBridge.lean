module

public import CriticalQueryActualLateNativeCyclicJanossyMarginal
public import CriticalQueryTrueResidualForestNativeCorePlantedPhysicalToPGW
@[expose] public section

/-! The Janossy-recorded physical tape and the physical planted-canvas
construction use the same uniform labelled placement. This is a
pathwise identity on positive planted samples, not an asymptotic
comparison of their conditional laws. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeCyclicKeyOfCanvas {r : ℕ} (c : NativeQueryCanvas r) : NativeLabelledCycleBlock r :=
  nativeCycleKeyFromPairs r (c.map Prod.snd |>.getD ∅)

set_option maxHeartbeats 2700000 in
theorem native_cyclic_tape_placement_equals_physical_canvas
    (G : SimpleGraph V) [DecidableRel G.Adj] (r n : ℕ) (hr : r≤Fintype.card V) (d : V)
    (w : ForestCorePacket V) (X : Finset V)
    (hm : ((forestCorePacketNonzero w).biUnion id).card≤r)
    (hX : X∈((univ : Finset V)\((forestCorePacketNonzero w).biUnion id)).powersetCard
      (r-((forestCorePacketNonzero w).biUnion id).card)) :
    let K := (forestCorePacketNonzero w).biUnion id
    let k := r-K.card
    let hk : k≤((univ : Finset V)\K).card := by
      rw [card_sdiff_of_subset (subset_univ K),card_univ]
      exact Nat.sub_le_sub_right hr _
    let T := forestCorePacketCursor r hr w
    nativeCyclicTapeKeyPlacement G r hr d n (w,forestPlantedEagerTape G T (K∪X) n)=
      mapLaw (forestPlantedPhysicalCanvasKernel G K X k n r hk d) nativeCyclicKeyOfCanvas := by
  classical
  intro K k hk T
  have hXE := mem_powersetCard.mp hX
  let S := K∪X
  have hSK : K⊆S := subset_union_left
  have hS : S.card=r := by
    have hDis : Disjoint K X := Finset.disjoint_left.mpr (fun x hx hxx=>(mem_sdiff.mp (hXE.1 hxx)).2 hx)
    unfold S
    rw [card_union_of_disjoint hDis,hXE.2]
    change K.card+(r-K.card)=r
    exact Nat.add_sub_of_le hm
  have hT : T=forestPlantedCursor K k hk := rfl
  let tape := forestPlantedEagerTape G T S n
  let F := (forestPlantedTapeEnd G T n tape).state.processed
  have hInit : liveInvariant G S T.state := by
    rw [hT]
    apply forest_planted_fifo_start G _ _ _
    · exact nodup_toList K
    · simpa using hSK
    · exact subset_univ S
  have hInitP : T.state.processed⊆S := by rw [hT]; exact empty_subset _
  have hQuota : T.quota=(S∩T.state.unseen).card := by
    have he : S∩T.state.unseen=X := by
      rw [hT]
      change (K∪X)∩(univ\K.toList.toFinset)=X
      ext x
      have hs (h : x∈X) : x∉K := (mem_sdiff.mp (hXE.1 h)).2
      by_cases hx : x∈X <;> simp [hx,hs]
    rw [he]
    exact hXE.2.symm
  obtain ⟨⟨ys,hRun,_,_⟩,_,_⟩:=forest_planted_eager_legal_run G T S hInit hQuota (fun _=>0) n
  have hF : F⊆S := forest_true_run_processed_subset G S hRun hInit hInitP
  have hSize : F.card≤r := (card_le_card hF).trans_eq hS
  unfold nativeCyclicTapeKeyPlacement
  dsimp only
  rw [dite_eq_left hSize]
  unfold forestPlantedPhysicalCanvasKernel
  dsimp only
  rw [dite_eq_left hS]
  have hPhys : (canonicalHistory G (forestPlantedCursor K k hk)
      (finalHistory n [] (forestPlantedEagerTape G (forestPlantedCursor K k hk) S n))).state.processed=F := by
    rw [←hT]
    rfl
  rw [dite_eq_left (show _≤r from hPhys.symm ▸ hSize),map_comp_law]
  have hPlace := native_labelled_closed_block_same_placement G S F r d hS hF
  have hLaw := congrArg (fun A=>mapLaw A (nativeCycleKeyFromPairs r)) hPlace.symm
  convert hLaw using 2 <;> rfl

#print axioms native_cyclic_tape_placement_equals_physical_canvas
end
end JSP960.CriticalQuery.FixedSample

