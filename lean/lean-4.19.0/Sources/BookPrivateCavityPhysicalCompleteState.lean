module

public import BookPrivateCavityPhysicalComplete
public import BookPrivateCavityIntegerWheelFixed
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
noncomputable local instance : DecidableEq Offer := Classical.decEq _
local instance : BEq Edge := instBEqOfDecidableEq

def physicalCompleteStateOK (N : ℕ) (s : TrackingState) : Prop :=
  s.graph.Nodup ∧ s.graph.toFinset.card+3*s.index=N.choose 2 ∧
    ∀ e∈s.graph, e.1<e.2 ∧ e.2<N

theorem physicalCompleteStateOK_start (N : ℕ) :
    physicalCompleteStateOK N (physicalCompleteTrackingState N) := by
  refine ⟨Finset.nodup_toList _,?_,fun _ h => physicalCompleteGraph_labels N h⟩
  simp [physicalCompleteTrackingState,physicalCompleteGraph,physicalCompleteEdges_card]

theorem removeOffer_card_add_three (g : Graph) (t : Offer) (hg : g.Nodup) (ht : Eligible g t) :
    (removeOffer g t).toFinset.card+3=g.toFinset.card := by
  rcases ht with ⟨h1,h2,h3⟩
  let a : Edge := (t.a,t.b)
  let b : Edge := (t.b,t.c)
  let c : Edge := (t.a,t.c)
  have hab : b≠a := fun h => t.ab.ne (congrArg Prod.fst h).symm
  have hac : c≠a := fun h => t.bc.ne (congrArg Prod.snd h).symm
  have hbc : c≠b := fun h => t.ab.ne (congrArg Prod.fst h)
  have hb : b∈g.erase a := (List.mem_erase_of_ne hab).mpr h2
  have hc : c∈(g.erase a).erase b :=
    (List.mem_erase_of_ne hbc).mpr ((List.mem_erase_of_ne hac).mpr h3)
  have hlen1 := List.length_erase_of_mem (show a∈g from h1)
  have hlen2 := List.length_erase_of_mem hb
  have hlen3 := List.length_erase_of_mem hc
  have hpos1 := List.length_pos_of_mem (show a∈g from h1)
  have hpos2 := List.length_pos_of_mem hb
  have hpos3 := List.length_pos_of_mem hc
  rw [List.toFinset_card_of_nodup (remove_nodup hg t),List.toFinset_card_of_nodup hg]
  change (((g.erase a).erase b).erase c).length+3=g.length
  omega

theorem physicalCompleteStateOK_next {N : ℕ} {s : TrackingState} {t : Offer}
    (hs : physicalCompleteStateOK N s) (ht : Eligible s.graph t) :
    physicalCompleteStateOK N (trackingNext (physicalCompleteOffers N) ∅ s t) := by
  refine ⟨remove_nodup hs.1 t,?_,fun _ he => hs.2.2 _ (mem_of_mem_remove he)⟩
  have h := removeOffer_card_add_three s.graph t hs.1 ht
  have h' := hs.2.1
  change (removeOffer s.graph t).toFinset.card+3*(s.index+1)=N.choose 2
  omega

theorem physicalCompleteStateOK_pool {N : ℕ} {s : TrackingState}
    (hs : physicalCompleteStateOK N s) {t : Offer} (ht : Eligible s.graph t) :
    t∈physicalCompleteOffers N := by
  have hc := (hs.2.2 _ ht.2.1).2
  refine mem_physicalCompleteOffers.mpr ?_
  intro v hv
  rw [Finset.mem_range]
  simp only [faceVerts,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · exact t.ab.trans (t.bc.trans hc)
  · exact t.bc.trans hc
  · exact hc

theorem physicalCompleteStateOK_realMass {N : ℕ} {s : TrackingState}
    (hs : physicalCompleteStateOK N s) :
    wheelCutMass (N.choose 2:ℝ) s.index=(s.graph.toFinset.card:ℝ) := by
  have h : (s.graph.toFinset.card:ℝ)+3*(s.index:ℝ)=(N.choose 2:ℝ) := by
    exact_mod_cast hs.2.1
  unfold wheelCutMass
  linarith only [h]

theorem physicalComplete_trackingHit_add_sound_stop {N : ℕ} (stop P : TrackingState→Prop)
    (n : ℕ) (s : TrackingState) (hs : physicalCompleteStateOK N s) :
    trackingHit (physicalCompleteOffers N) ∅ (fun z => stop z ∨ ¬physicalCompleteStateOK N z) P n s =
      trackingHit (physicalCompleteOffers N) ∅ stop P n s := by
  classical
  let T := physicalCompleteOffers N
  induction n generalizing s with
  | zero => simp only [trackingHit_zero]
  | succ n ih =>
    by_cases hp : P s
    · rw [trackingHit_now T ∅ _ _ _ _ hp,trackingHit_now T ∅ _ _ _ _ hp]
    by_cases hstop : stop s
    · rw [trackingHit_stop T ∅ _ _ _ _ hp (Or.inl (Or.inl hstop)),
          trackingHit_stop T ∅ _ _ _ _ hp (Or.inl hstop)]
    by_cases hl : (ordinaryChoices T s.graph ∅).Nonempty
    · rw [trackingHit_go T ∅ _ _ _ _ hp (by tauto) hl,
          trackingHit_go T ∅ _ _ _ _ hp hstop hl]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      exact ih _ (physicalCompleteStateOK_next hs (Finset.mem_filter.mp ha).2.1)
    · rw [trackingHit_stop T ∅ _ _ _ _ hp (Or.inr hl),
          trackingHit_stop T ∅ _ _ _ _ hp (Or.inr hl)]

end JSP960.BookPrivateCavity

