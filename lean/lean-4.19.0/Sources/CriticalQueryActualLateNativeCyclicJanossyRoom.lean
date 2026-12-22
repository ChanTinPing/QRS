module

public import CriticalQueryTrueResidualForestNativeCoreJanossyLaw
public import CriticalQueryTrueResidualForestNativeCorePlantedOrdinalTapeLaw
@[expose] public section

/-! At a closed planted physical tape the unread quota and room have
deterministic uniform lower bounds. These bound the Bernoulli sandwich
rate using the same genuine exploration, not an independent hole. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 3200000 in
theorem native_cyclic_closed_planted_room
    (G : SimpleGraph V) [DecidableRel G.Adj] (r n : ℕ) (hr : r≤Fintype.card V)
    (w : ForestCorePacket V) (S : Finset V) (hS : S.card=r)
    (D : ℝ) (hD : 0≤D) (hDeg : ∀x,degreeReal G x≤D)
    (hK : (forestCorePacketNonzero w).biUnion id⊆S)
    (hClose : active (forestPlantedTapeEnd G (forestCorePacketCursor r hr w) n
      (forestPlantedEagerTape G (forestCorePacketCursor r hr w) S n)).state.queue=[]) :
    let K := (forestCorePacketNonzero w).biUnion id
    let T := forestCorePacketCursor r hr w
    let F := forestPlantedTapeEnd G T n (forestPlantedEagerTape G T S n)
    let s := r-F.state.processed.card
    F.quota=s ∧ r-n≤s ∧
      (Fintype.card V:ℝ)-(K.card:ℝ)-(n:ℝ)*D≤(F.state.unseen.card:ℝ) := by
  classical
  intro K T F s
  have hT : T=forestPlantedCursor K (r-K.card) (by rw [card_sdiff_of_subset (subset_univ K),card_univ]; omega) := rfl
  have hKS : K⊆S := hK
  have hU : T.state.unseen=(univ : Finset V)\K := by
    rw [hT]
    change univ\K.toList.toFinset=univ\K
    simp
  have hQ : T.quota=(S∩T.state.unseen).card := by
    have hSX : S∩T.state.unseen=S\K := by rw [hU]; ext x; simp
    rw [hSX,card_sdiff_of_subset hKS,hS]
    rfl
  have hInit : liveInvariant G S T.state := by
    rw [hT]
    exact forest_planted_fifo_start G univ S K.toList (nodup_toList _)
      (by simpa using hKS) (subset_univ S)
  have hT₀ : T.state.processed=∅ := by rw [hT];rfl
  obtain ⟨⟨ys,hRun,hNr,hLength⟩,_,_⟩ :=
    forest_planted_eager_legal_run G T S hInit hQ (fun _=>0) n
  change TrueBFSRun G S T.state ys F.state at hRun
  have hp := hRun.processed_card_le_initial_add_length G S
  rw [hT₀,card_empty,zero_add] at hp
  have hss : r-n≤s := Nat.sub_le_sub_left (hp.trans hLength) r
  have hS' := forest_true_run_processed_subset G S hRun hInit (by rw [hT₀]; exact empty_subset _)
  have hCons := hRun.invariant G S hInit
  have hRest : S∩F.state.unseen=S\F.state.processed := by
    have hA : oldActive F.state=∅ := by unfold oldActive; rw [hClose]; rfl
    ext x
    simp only [mem_inter,mem_sdiff]
    constructor
    · rintro ⟨hS,hU⟩
      exact ⟨hS,fun hx=>Finset.disjoint_left.mp hCons.2.2.2.2.1 hx hU⟩
    · rintro ⟨hS,hNot⟩
      have hx := hCons.2.2.2.2.2.1 hS
      simp [hA,hNot] at hx
      exact ⟨hS,hx⟩
  have hHist := forest_planted_eager_history_legal G T S hQ
    (forest_planted_eager_tape_history G T S n [] (.nil))
  have hFQ : F.quota=s := by
    have hh : F.quota=(S∩F.state.unseen).card := hHist.1
    rw [hh,hRest,card_sdiff_of_subset hS',hS]
  have hR : F.state.roots=K := by
    rw [hRun.roots_eq_no_restart G S hNr,hT]
    change K.toList.toFinset=K
    simp
  have hRoots : T.state.roots=K := by
    rw [hT]
    change K.toList.toFinset=K
    simp
  have hPop := hRun.actual_population G S univ (by rw [hU,hRoots,hT₀]; simp [actualUnseen,neighborUnion])
  rw [hR] at hPop
  let J := neighborUnion G univ F.state.processed
  have hJ : (J.card:ℝ)≤(n:ℝ)*D := by
    unfold J neighborUnion
    have hCount := (card_biUnion_le (s:=F.state.processed) (t:=fun y=>hostHits G y univ))
    calc
      _ ≤ ∑ y∈F.state.processed,((hostHits G y univ).card:ℝ) := by exact_mod_cast hCount
      _ ≤ ∑ _y∈F.state.processed,D := sum_le_sum (fun y _=>hDeg y)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.trans hLength) hD
  have hCover : Fintype.card V≤F.state.unseen.card+K.card+J.card := by
    have hUn := card_union_le K J
    have hAll := card_sdiff_add_card_inter (univ : Finset V) (K∪J)
    rw [univ_inter,card_univ] at hAll
    change F.state.unseen=univ\(K∪J) at hPop
    rw [←hPop] at hAll
    omega
  have hCover' : (Fintype.card V:ℝ)≤(F.state.unseen.card:ℝ)+(K.card:ℝ)+(J.card:ℝ) := by exact_mod_cast hCover
  exact ⟨hFQ,hss,by linarith [hCover',hJ]⟩

#print axioms native_cyclic_closed_planted_room
end
end JSP960.CriticalQuery.FixedSample

