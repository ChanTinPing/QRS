module

public import CriticalQueryActualLateOrderedJointPosterior
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ordered_law_eq_on_positive_side {A : Type*} [Fintype A] (P Q : FiniteLaw A)
    (h : ∀ a,0<Q.mass a→P.mass a=Q.mass a) : P=Q := by
  classical
  have hL (a : A) : 0≤P.mass a-Q.mass a := by
    by_cases hQ : 0<Q.mass a
    · rw [h a hQ,sub_self]
    · rw [le_antisymm (le_of_not_gt hQ) (Q.nonneg a),sub_zero]
      exact P.nonneg a
  have hS : (∑ a,(P.mass a-Q.mass a))=0 := by rw [sum_sub_distrib,P.total,Q.total,sub_self]
  apply eqLaw_of_mass
  funext a
  have h1 := single_le_sum (fun b (_ : b∈(univ : Finset A))=>hL b) (mem_univ a)
  rw [hS] at h1
  exact sub_eq_zero.mp (le_antisymm h1 (hL a))

def orderedSampleJoint (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W n : ℕ) :
    FiniteLaw (Finset V×Path (IntegerAction W×OrderedArrival W V) n) :=
  join (retainedSliceLaw T.state.unseen T.quota T.valid) (fun S=>orderedSampleTape G W S n T)

set_option maxHeartbeats 1000000 in
/-- A single uniform retained sample, an actual ordered exposure, and its
literal residual label set. This is a joint measure identity, not just
a row-wise posterior or a law on some abstract sample with the same size. -/
theorem ordered_sample_joint_true_tape_and_residual
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W n : ℕ)
    (hCap : ∀ x,(hostHits G x T.state.unseen).card≤W+2) :
    letI : DecidableEq (Path (IntegerAction W×OrderedArrival W V) n × Finset V) := Classical.decEq _
    mapLaw (orderedSampleJoint G T W n) (fun z=>
      let E := orderedForwardCursor G W n T z.2
      (z.2,z.1∩E.state.unseen))=
      join (orderedTrueTape G W n T) (fun z=>
        let E := orderedForwardCursor G W n T z
        retainedSliceLaw E.state.unseen E.quota E.valid) := by
  classical
  letI : DecidableEq (Path (IntegerAction W×OrderedArrival W V) n × Finset V) := Classical.decEq _
  let P := retainedSliceLaw T.state.unseen T.quota T.valid
  let A := orderedTrueTape G W n T
  let F := orderedForwardCursor G W n T
  let L := fun z=>retainedSliceLaw (F z).state.unseen (F z).quota (F z).valid
  let Q := fun S=>orderedSampleTape G W S n T
  have hL (w : Path (IntegerAction W×OrderedArrival W V) n) (S0 : Finset V) :
      (mapLaw (orderedSampleJoint G T W n) (fun z=>(z.2,z.1∩(F z.2).state.unseen))).mass (w,S0)=
      sliceMean T.state.unseen T.quota (fun S=>(Q S).mass w*(if S∩(F w).state.unseen=S0 then 1 else 0)) := by
    have hp := pathMean_sliceLaw T.state.unseen T.quota T.valid (fun S=>(Q S).mass w*
        (if S∩(F w).state.unseen=S0 then 1 else 0))
    rw [←hp]
    unfold orderedSampleJoint mapLaw pushMass pathMean
    dsimp only
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro S _
    rw [sum_eq_single w]
    · change (if (w,S∩(F w).state.unseen)=(w,S0) then P.mass S*(Q S).mass w else 0)=_
      simp only [Prod.mk.injEq,true_and]
      by_cases h : S∩(F w).state.unseen=S0 <;> simp [h,P]
    · intro v _ hv
      change (if (v,S∩(F v).state.unseen)=(w,S0) then P.mass S*(Q S).mass v else 0)=0
      refine if_neg (fun h=>hv (congrArg Prod.fst h))
    · simp [L]
  apply ordered_law_eq_on_positive_side
  rintro ⟨w,S0⟩ h
  change 0<A.mass w*(L w).mass S0 at h
  have hw : 0<A.mass w := pos_of_mul_pos_left h ((L w).nonneg _)
  change (mapLaw (orderedSampleJoint G T W n) (fun z=>(z.2,z.1∩(F z.2).state.unseen))).mass (w,S0)=
    A.mass w*(L w).mass S0
  rw [hL,ordered_actual_sample_tape_posterior_mean G W n T hCap w hw
    (fun S=>if S=S0 then 1 else 0)]
  have hf : sliceMean (F w).state.unseen (F w).quota (fun S=>if S=S0 then (1:ℝ) else 0)=(L w).mass S0 := by
    rw [←pathMean_sliceLaw (F w).state.unseen (F w).quota (F w).valid]
    unfold pathMean
    rw [sum_eq_single S0]
    · simp [L]
    · intro z _ hz; simp [hz]
    · simp [L]
  rw [hf]

#print axioms ordered_sample_joint_true_tape_and_residual
end
end JSP960.CriticalQuery.FixedSample

