module

public import CriticalQueryActualLateOrderedLocalPosterior
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Literal graph exploration after one retained set has already been
sampled. Roots are uniform among remaining retained labels and children
are exposed together in a uniformly random order. -/
def trueOrderedSampleRow (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
    (T : CanonicalCursor V) (S : Finset V) : FiniteLaw (IntegerAction W×OrderedArrival W V) := by
  classical
  exact match T.state.queue.current with
  | [] =>
    if h : (S∩T.state.unseen).Nonempty then
      mapLaw (uniformRootLaw (S∩T.state.unseen) h) (fun x=>(none,some (.inr x)))
    else dummy (none,none)
  | x::_ =>
    let H := S∩hostHits G x T.state.unseen
    if h : H.card≤W+2 then
      let m : Fin (W+3) := ⟨H.card,Nat.lt_succ_of_le h⟩
      mapLaw (physicalOrderedChildFiber H m (by rfl)) (fun z=>(some m,z))
    else dummy (none,none)

theorem trueOrderedSampleRow_depends_only_on_unseen
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
    (T : CanonicalCursor V) (S S' : Finset V) (h : S∩T.state.unseen=S'∩T.state.unseen) :
    trueOrderedSampleRow G W T S=trueOrderedSampleRow G W T S' := by
  classical
  cases hQ : T.state.queue.current with
  | nil => simp only [trueOrderedSampleRow,hQ,h]
  | cons x L =>
    have hb : S∩hostHits G x T.state.unseen=S'∩hostHits G x T.state.unseen := by
      have hh (X : Finset V) : X∩hostHits G x T.state.unseen=(X∩T.state.unseen)∩hostHits G x T.state.unseen := by
        ext y
        simp only [mem_inter]
        exact ⟨fun h=>⟨⟨h.1,(filter_subset _ _) h.2⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
      rw [hh S,hh S',h]
    simp only [trueOrderedSampleRow,hQ,hb]

theorem true_ordered_sample_root_atom
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (hQ : T.state.queue.current=[]) (S : Finset V) (hS : S⊆T.state.unseen) (x : V) :
    (trueOrderedSampleRow G W T S).mass (none,some (.inr x))=
      if x∈S then 1/(S.card:ℝ) else 0 := by
  classical
  simp only [trueOrderedSampleRow,hQ,inter_eq_left.mpr hS]
  split
  · rename_i h
    simp only [mapLaw,pushMass,Prod.mk.injEq,Option.some.injEq,Sum.inr.injEq,true_and,sum_ite_eq',mem_univ,ite_true,uniformRootLaw]
  · rename_i h
    rw [not_nonempty_iff_eq_empty] at h
    subst S
    simp [dummy]

theorem true_ordered_sample_pop_atom
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (x : V) (old : List V) (hQ : T.state.queue.current=x::old)
    (hCap : (hostHits G x T.state.unseen).card≤W+2)
    (S : Finset V) (m : Fin (W+3)) (w : Path (Option V) m.val)
    (hAd : orderedDrawAdmissible (hostHits G x T.state.unseen) m.val w) :
    let B := hostHits G x T.state.unseen
    let H := drawnOrderFinset m.val w
    let hH : m.val≤H.card := by
      obtain ⟨hn,hl,_⟩:=ordered_draw_admissible_geometry _ _ _ hAd
      change m.val≤(drawnOrderFinset m.val w).card
      rw [drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hn,hl]
    (trueOrderedSampleRow G W T S).mass (some m,orderedChildPayload m w)=
      if S∩B=H then (trueUniformOrderedDraw m.val H hH).mass w else 0 := by
  classical
  let B := hostHits G x T.state.unseen
  let H := drawnOrderFinset m.val w
  let Z := S∩B
  obtain ⟨hn,hl,_⟩:=ordered_draw_admissible_geometry _ _ _ hAd
  have hH : H.card=m.val := by rw [show H=drawnOrderFinset m.val w from rfl,drawnOrderFinset_eq_list,
    List.toFinset_card_of_nodup hn,hl]
  have hZ : Z.card≤W+2 := (card_le_card inter_subset_right).trans hCap
  let n : Fin (W+3) := ⟨Z.card,Nat.lt_succ_of_le hZ⟩
  let P := physicalOrderedChildFiber Z n (by rfl)
  let f := fun z : OrderedArrival W V=>(some n,z)
  change (trueOrderedSampleRow G W T S).mass (some m,orderedChildPayload m w)=
    if Z=H then (trueUniformOrderedDraw m.val H hH.ge).mass w else 0
  have hLaw : trueOrderedSampleRow G W T S=mapLaw P f := by
    have hZ' : (S∩hostHits G x T.state.unseen).card≤W+2 := hZ
    simp only [trueOrderedSampleRow,hQ,dite_eq_left hZ',P,n,Z,B,f]
  rw [hLaw]
  by_cases hEq : n=m
  · have he : f=(fun z=>(some m,z)) := by funext z; rw [show f z=(some n,z) from rfl,hEq]
    rw [he]
    have hf : (mapLaw P (fun z=>(some m,z))).mass (some m,orderedChildPayload m w)=P.mass (orderedChildPayload m w) := by
      simp only [mapLaw,pushMass,Prod.mk.injEq,true_and,sum_ite_eq',mem_univ,ite_true]
    rw [hf]
    have hM : m.val≤Z.card := (congrArg Fin.val hEq).ge
    have hP : P=physicalOrderedChildFiber Z m hM := by unfold P; congr
    rw [hP,ordered_child_fiber_payload_mass]
    by_cases hz : Z=H
    · simp only [hz,ite_true]
    · rw [ite_eq_right hz,ordered_draw_atom]
      apply ite_eq_right
      intro ha
      obtain ⟨_,_,hh⟩:=ordered_draw_admissible_geometry _ _ _ ha
      have hCard : Z.card=H.card := (congrArg Fin.val hEq).trans hH.symm
      exact hz ((eq_of_subset_of_card_le hh hCard.le).symm)
  · have hNo : Z≠H := fun h=>hEq (Fin.ext (by change Z.card=m.val; rw [h,hH]))
    rw [ite_eq_right hNo]
    simp only [mapLaw,pushMass]
    apply sum_eq_zero
    intro z _
    refine ite_eq_right ?_
    intro h
    exact hEq (Option.some.inj (congrArg Prod.fst h))

#print axioms true_ordered_sample_root_atom
#print axioms true_ordered_sample_pop_atom
end
end JSP960.CriticalQuery.FixedSample

