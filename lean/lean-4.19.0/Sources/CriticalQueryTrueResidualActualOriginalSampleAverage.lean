module

public import CriticalQueryTrueResidualForestActualEditOriginalHole
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ordered_sample_union_at_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) (r W n : ℕ) (hr : r≤R.card) (hS : S∈R.powersetCard r)
    (hCap : ∀ x,(hostHits G x R).card≤W+2)
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hw : 0<(orderedSampleTape G W S n (initCanonical R r hr)).mass w)
    (he : active (orderedForwardCursor G W n (initCanonical R r hr) w).state.queue=[]) :
    let F := (orderedForwardCursor G W n (initCanonical R r hr) w).state
    F.processed∪(S∩F.unseen)=S := by
  let T := initCanonical R r hr
  let A := (orderedForwardCursor G W n T w).state
  have hSP := (mem_powersetCard.mp hS).1
  have hI : liveInvariant G S T.state := initial_invariant G R S hSP
  have hQ : T.quota=(S∩T.state.unseen).card := by
    change r=(S∩R).card
    rw [inter_eq_left.mpr hSP,(mem_powersetCard.mp hS).2]
  obtain ⟨hRun,_,_⟩:=ordered_sample_true_recorded G S W n T hI hQ hCap w hw
  obtain ⟨_,hBFS⟩:=hRun.forget_marks G S
  have hd : A.processed⊆S := (hBFS.discovered_positive_and_roots G S hI
    (by simp [T,initCanonical,initialState]) (by simp [T,initCanonical,initialState])).1
  obtain ⟨_,heq,_⟩:=ordered_sample_true_closed_hole G R S r W n hr hS hCap w hw he
  change A.processed ∪ (S∩A.unseen)=S
  rw [heq,union_sdiff_self_eq_union,union_eq_right.mpr hd]

/-- Average an original-sample failure over any selected true empty
histories and their *same* residual draw. A rare fine trace is never used
as a denominator. This directly protects the source-weighted TV energy. -/
theorem ordered_empty_residual_average_original_guard
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (r W n : ℕ) (hr : r≤R.card)
    (hCap : ∀ x,(hostHits G x R).card≤W+2)
    (guard : Path (IntegerAction W×OrderedArrival W V) n→Prop)
    (f : Finset V→ℝ) (hf : ∀ S,0≤f S) :
    let T := initCanonical R r hr
    let F := orderedForwardCursor G W n T
    let J := join (orderedTrueTape G W n T) (fun w=>
      retainedSliceLaw (F w).state.unseen (F w).quota (F w).valid)
    pathMean J (fun z=>if guard z.1 ∧ active (F z.1).state.queue=[] then
      f ((F z.1).state.processed∪z.2) else 0)≤sliceMean R r f := by
  classical
  dsimp only
  let : DecidableEq (Path (IntegerAction W×OrderedArrival W V) n × Finset V) := Classical.decEq _
  let T := initCanonical R r hr
  let F := orderedForwardCursor G W n T
  have hJ := ordered_sample_joint_true_tape_and_residual G T W n hCap
  change mapLaw (orderedSampleJoint G T W n) (fun z=>(z.2,z.1∩(F z.2).state.unseen))=
    join (orderedTrueTape G W n T) (fun w=>retainedSliceLaw (F w).state.unseen (F w).quota (F w).valid) at hJ
  change pathMean (join (orderedTrueTape G W n T) (fun w=>
    retainedSliceLaw (F w).state.unseen (F w).quota (F w).valid)) _≤_
  rw [←hJ,pathMean_mapLaw,←pathMean_sliceLaw R r hr]
  have hMean : pathMean (orderedSampleJoint G T W n) (fun z=>f z.1)=pathMean (retainedSliceLaw R r hr) f := by
    unfold orderedSampleJoint
    rw [pathMean_join_exact]
    have h (S : Finset V) :
        pathMean (orderedSampleTape G W S n T) (fun _=>f S)=f S := by
      unfold pathMean
      rw [←sum_mul,(orderedSampleTape G W S n T).total,one_mul]
    simp only [h]
    rfl
  rw [←hMean]
  unfold pathMean
  apply sum_le_sum
  rintro ⟨S,w⟩ _
  let Q := orderedSampleJoint G T W n
  by_cases hP : 0<Q.mass (S,w)
  · have hP' : 0<(retainedSliceLaw R r hr).mass S*(orderedSampleTape G W S n T).mass w:=hP
    have hPos := pos_of_mul_pos_left hP' ((orderedSampleTape G W S n T).nonneg _)
    have hS : S∈R.powersetCard r := by
      by_contra hn
      have hz : (retainedSliceLaw R r hr).mass S=0 := by unfold retainedSliceLaw; exact ite_eq_right hn
      exact hPos.ne' hz
    have hw := pos_of_mul_pos_right hP' ((retainedSliceLaw R r hr).nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Q.nonneg _)
    dsimp only [Function.comp_apply]
    split_ifs with hh
    · rw [ordered_sample_union_at_empty G R S r W n hr hS hCap w hw hh.2]
    · exact hf S
  · have hz : Q.mass (S,w)=0 := le_antisymm (le_of_not_gt hP) (Q.nonneg _)
    change Q.mass (S,w)*_≤Q.mass (S,w)*_
    rw [hz,zero_mul,zero_mul]

end
end JSP960.CriticalQuery.FixedSample

