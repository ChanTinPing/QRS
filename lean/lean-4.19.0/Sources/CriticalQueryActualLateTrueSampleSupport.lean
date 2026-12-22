module

public import CriticalQueryActualLateTrueStoppedGeometry
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_ordered_sample_positive_implies_true_positive
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W j : ℕ)
    (hCap : ∀ x,(hostHits G x T.state.unseen).card≤W+2)
    (S : Finset V) (hS : S∈T.state.unseen.powersetCard T.quota)
    (w : Path (IntegerAction W×OrderedArrival W V) j)
    (hW : 0<(orderedSampleTape G W S j T).mass w) :
    0<(orderedTrueTape G W j T).mass w := by
  classical
  let A := Path (IntegerAction W×OrderedArrival W V) j
  let : DecidableEq (A×Finset V) := Classical.decEq _
  let Q := orderedSampleJoint G T W j
  let f := fun z : Finset V×A=>(z.2,z.1∩(orderedForwardCursor G W j T z.2).state.unseen)
  have hSlice : 0<(retainedSliceLaw T.state.unseen T.quota T.valid).mass S := by
    change 0<(if S∈T.state.unseen.powersetCard T.quota then 1/((T.state.unseen.powersetCard T.quota).card:ℝ) else 0)
    rw [ite_eq_left hS]
    exact one_div_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ⟨S,hS⟩))
  have hJ : 0<Q.mass (S,w) := mul_pos hSlice hW
  have hM : 0<(mapLaw Q f).mass (f (S,w)) := by
    unfold mapLaw pushMass
    exact hJ.trans_le (by
      simpa only [ite_eq_left rfl] using! single_le_sum (f:=fun z=>if f z=f (S,w) then Q.mass z else 0)
        (fun z _=>by by_cases he : f z=f (S,w) <;> simp [he,Q.nonneg z])
        (mem_univ (S,w)))
  have hLaw := ordered_sample_joint_true_tape_and_residual G T W j hCap
  change mapLaw Q f=_ at hLaw
  rw [hLaw] at hM
  let F := orderedForwardCursor G W j T w
  change 0<(orderedTrueTape G W j T).mass w*
    (retainedSliceLaw F.state.unseen F.quota F.valid).mass (S∩F.state.unseen) at hM
  exact pos_of_mul_pos_left hM ((retainedSliceLaw F.state.unseen F.quota F.valid).nonneg _)

/-- Literal retained roster separates into the discovered ordered list
and the same sample remaining in the true physical hole. -/
theorem true_stopped_sample_roster_concatenation
    (G : SimpleGraph V) [DecidableRel G.Adj] (W r K j : ℕ)
    (hr : r≤(univ : Finset V).card) (hj : j≤r) (d : V)
    (hCap : ∀ x,(hostHits G x (univ : Finset V)).card≤W+2)
    (S : Finset V) (hS : S∈(univ : Finset V).powersetCard r)
    (w : Path (IntegerAction W×OrderedArrival W V) j)
    (hw : 0<(orderedSampleTape G W S j (initCanonical univ r hr)).mass w)
    (hStop : firstLateEmpty K j (mapPath Prod.fst j w)=some j) :
    let F := orderedForwardCursor G W j (initCanonical univ r hr) w
    let L := chronologicalOrderedBirths (finalHistory j [] w)
    let R := (S∩F.state.unseen).toList
    active F.state.queue=[] ∧ (L++R).Nodup ∧ (L++R).toFinset=S ∧ (L++R).length=r := by
  let T := initCanonical (univ : Finset V) r hr
  let F := orderedForwardCursor G W j T w
  let L := chronologicalOrderedBirths (finalHistory j [] w)
  let R := S∩F.state.unseen
  have hT : 0<(orderedTrueTape G W j T).mass w :=
    actual_ordered_sample_positive_implies_true_positive G T W j hCap S hS w hw
  obtain ⟨hQ,hN,hL,_,hQuota⟩:=true_visible_stop_exact_geometry G W r K j hr hj d hCap w hT hStop
  change L.Nodup at hN
  change L.toFinset=F.state.processed at hL
  have hClosed := ordered_sample_true_closed_hole G univ S r W j hr hS hCap w hw hQ
  have hR : R=S\F.state.processed := hClosed.2.1
  have hC : (initCanonical (univ : Finset V) r hr).quota=
      (S∩(initCanonical (univ : Finset V) r hr).state.unseen).card := by
    change r=(S∩univ).card
    rw [inter_univ,(mem_powersetCard.mp hS).2]
  obtain ⟨hRun,hI,_⟩:=ordered_sample_true_recorded G S W j T
    (initial_invariant G univ S (subset_univ _)) hC hCap w hw
  obtain ⟨_,hBFS⟩:=hRun.forget_marks G S
  have hSub : F.state.processed⊆S :=
    (hBFS.discovered_positive_and_roots G S (initial_invariant G univ S (subset_univ _))
      (by simp [T,initCanonical,initialState]) (by simp [T,initCanonical,initialState])).1
  change active F.state.queue=[] ∧ (L++R.toList).Nodup ∧ (L++R.toList).toFinset=S ∧ (L++R.toList).length=r
  refine ⟨hQ,?_,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨hN,R.nodup_toList,?_⟩
    intro z hz w hq he
    subst w
    have hZ : z∈F.state.processed := hL ▸ List.mem_toFinset.mpr hz
    have hRr : z∈R := mem_toList.mp hq
    rw [hR] at hRr
    exact (mem_sdiff.mp hRr).2 hZ
  · rw [List.toFinset_append,toList_toFinset,hL,hR,union_sdiff_of_subset hSub]
  · rw [List.length_append,length_toList,←List.toFinset_card_of_nodup hN,hL,hR,card_sdiff_of_subset hSub,
      (mem_powersetCard.mp hS).2]
    exact Nat.add_sub_of_le (by rw [←(mem_powersetCard.mp hS).2]; exact card_le_card hSub)

#print axioms actual_ordered_sample_positive_implies_true_positive
#print axioms true_stopped_sample_roster_concatenation
end
end JSP960.CriticalQuery.FixedSample
