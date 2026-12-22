module

public import CriticalQueryActualLateOrderedJointLaw
public import CriticalQueryReferenceVisibleSplice
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
def orderedExactPhysicalEvent (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (a : OrderedArrival W V) : Option (ExactBirthEvent V) :=
  match a with
  | none=>none
  | some (.inr x)=>some (.root x)
  | some (.inl s)=>T.state.queue.current.head?.map (fun x=>
    .batch x (drawnOrderList s.1.val s.2) (exactRecordedMarks G T.state (drawnOrderFinset s.1.val s.2)))

omit [Fintype V] in
theorem exact_marked_FIFO_append (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {A B C : LiveState V} {L M : List (ExactBirthEvent V)}
    (hL : ExactMarkedRecordedFIFO G S A L B) (hM : ExactMarkedRecordedFIFO G S B M C) :
    ExactMarkedRecordedFIFO G S A (L++M) C := by
  induction hL with
  | nil => exact hM
  | pop T F x old h born hn hb tape rest ih =>
    exact .pop T C x old h born hn hb _ (ih hM)
  | restart T F x h hx hd tape rest ih =>
    exact .restart T C x h hx hd _ (ih hM)

set_option maxHeartbeats 1100000 in
theorem ordered_sample_supported_true_physical_step
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (T : CanonicalCursor V) (W : ℕ) (hI : liveInvariant G S T.state)
    (hK : T.quota=(S∩T.state.unseen).card)
    (hCap : ∀ x,(hostHits G x T.state.unseen).card≤W+2)
    (a : IntegerAction W×OrderedArrival W V) (hp : 0<(trueOrderedSampleRow G W T S).mass a) :
    let T' := orderedCanonicalAdvance G W T a.2
    ExactMarkedRecordedFIFO G S T.state (orderedExactPhysicalEvent G T W a.2).toList T'.state ∧
      liveInvariant G S T'.state ∧ T'.quota=(S∩T'.state.unseen).card := by
  classical
  let U := T.state.unseen
  let T' := orderedCanonicalAdvance G W T a.2
  change ExactMarkedRecordedFIFO G S T.state (orderedExactPhysicalEvent G T W a.2).toList T'.state ∧
    liveInvariant G S T'.state ∧ T'.quota=(S∩T'.state.unseen).card
  cases hq : T.state.queue.current with
  | nil =>
    by_cases hnon : (S∩U).Nonempty
    · have hLaw : trueOrderedSampleRow G W T S=
          mapLaw (uniformRootLaw (S∩U) hnon) (fun x=>(none,some (Sum.inr x))) := by
        have hn : (S∩T.state.unseen).Nonempty:=hnon
        simp only [trueOrderedSampleRow,hq,dite_eq_left hn,U]
      rw [hLaw] at hp
      obtain ⟨x,hx,hP⟩:=positive_mapLaw_has_source _ _ a hp
      have hRet : x∈S∩U := by
        by_cases ho : x∈S∩U
        · exact ho
        · have hZ : (uniformRootLaw (S∩U) hnon).mass x=0 :=
            ite_eq_right ho
          exact False.elim (hP.ne' hZ)
      have he : active T.state.queue=[] := by simp [active,hq,hI.2.2.2.2.2.2.2 hq]
      have hNot : x∉T.state.processed := fun h=>disjoint_left.mp hI.2.2.2.2.1 h (mem_inter.mp hRet).2
      have hQ := (canonical_observed_root G S T hI hK x hRet he).2.2
      have hF : x∈U ∧ 0<T.quota ∧ T.quota-1≤(U.erase x).card := by
        refine ⟨(mem_inter.mp hRet).2,hK ▸ card_pos.mpr ⟨x,hRet⟩,?_⟩
        rw [card_erase_of_mem (mem_inter.mp hRet).2]
        exact Nat.sub_le_sub_right T.valid _
      change x∈T.state.unseen ∧ 0<T.quota ∧ T.quota-1≤(T.state.unseen.erase x).card at hF
      have hEq : T'.state=actualRestart T.state x ∧
          T'.quota=(S∩T'.state.unseen).card := by
        unfold T'
        rw [←hx]
        have hSame : orderedCanonicalAdvance G W T (some (.inr x))=canonicalAdvance G T (some (.inr x)) := by
          simp only [orderedCanonicalAdvance,hq,eraseOrderArrival]
        rw [hSame]
        exact ⟨by simp only [canonicalAdvance,hq,dite_eq_left hF],hQ⟩
      refine ⟨?_,hEq.1 ▸ restart_invariant G S T.state hI he x hRet hNot,hEq.2⟩
      rw [hEq.1,←hx]
      exact .restart _ _ x he hRet hNot [] (.nil _)
    · have hLaw : trueOrderedSampleRow G W T S=dummy (none,none) := by
        have hn : ¬(S∩T.state.unseen).Nonempty:=hnon
        simp only [trueOrderedSampleRow,hq,dite_eq_right hn]
      have hh : a=(none,none) := by
        rw [hLaw] at hp
        by_cases h : a=(none,none)
        · exact h
        · have hZ : (dummy (none,none) : FiniteLaw (IntegerAction W×OrderedArrival W V)).mass a=0 := by simp [dummy,h]
          exact False.elim (hp.ne' hZ)
      have hEq : T'=T := by
        unfold T'
        rw [hh]
        simp only [orderedCanonicalAdvance,hq,eraseOrderArrival,canonicalAdvance]
      rw [hEq,hh]
      exact ⟨.nil _,hI,hK⟩
  | cons x old =>
    let H := S∩hostHits G x U
    have hH : H.card≤W+2 := (card_le_card inter_subset_right).trans (hCap x)
    let m : Fin (W+3) := ⟨H.card,Nat.lt_succ_of_le hH⟩
    let P := trueUniformOrderedDraw m.val H (by rfl)
    have hLaw : trueOrderedSampleRow G W T S=mapLaw P (fun w=>(some m,orderedChildPayload m w)) := by
      have hH' : (S∩hostHits G x T.state.unseen).card≤W+2 := hH
      simp only [trueOrderedSampleRow,hq,dite_eq_left hH',H,U,P,m,physicalOrderedChildFiber,map_comp_law]
      rfl
    rw [hLaw] at hp
    obtain ⟨w,hw,hPos⟩:=positive_mapLaw_has_source P _ a hp
    have hAd : orderedDrawAdmissible H m.val w := by
      dsimp [P] at hPos
      rw [ordered_draw_atom] at hPos
      split at hPos <;> simp_all
    obtain ⟨hN,hLen,hB⟩ := ordered_draw_admissible_geometry _ _ _ hAd
    have hOrd : drawnOrderFinset m.val w=H := eq_of_subset_of_card_le hB (by
      rw [drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hN,hLen])
    have hT := ordered_canonical_parent_birth_step G W T S x old m w hq hK hOrd hN
    have hFit : drawnOrderFinset m.val w⊆hostHits G x T.state.unseen ∧
        (drawnOrderFinset m.val w).card≤T.quota ∧
        T.quota-(drawnOrderFinset m.val w).card≤(T.state.unseen\hostHits G x T.state.unseen).card := by
      rw [hOrd]
      refine ⟨inter_subset_right,?_,?_⟩
      · rw [hK]
        exact card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
      · change T.quota-(S∩hostHits G x U).card≤(U\hostHits G x U).card
        have hKu : T.quota=(S∩U).card:=hK
        rw [hKu,←intersection_quota_batch S U (hostHits G x U) (filter_subset _ _)]
        exact card_le_card inter_subset_right
    have hNext : T'.state=actualPop G T.state x (drawnOrderList m.val w) := by
      unfold T'
      rw [←hw]
      exact ordered_canonical_update_pop G W T x old m w hq hFit
    have hBorn : (drawnOrderList m.val w).toFinset=children G x T.state.unseen S := by
      rwa [←drawnOrderFinset_eq_list]
    refine ⟨?_,?_,?_⟩
    · rw [hNext,←hw]
      have hEvt : (orderedExactPhysicalEvent G T W (orderedChildPayload m w)).toList=
          [ExactBirthEvent.batch x (drawnOrderList m.val w) (exactRecordedMarks G T.state (drawnOrderFinset m.val w))] := by
        simp [orderedExactPhysicalEvent,orderedChildPayload,hq]
      rw [hEvt,drawnOrderFinset_eq_list]
      exact .pop _ _ x old hq _ hN hBorn [] (.nil _)
    · rw [hNext]
      exact pop_invariant G S T.state hI x old hq _ hN hBorn
    · unfold T'
      rw [←hw]
      exact hT.2

#print axioms ordered_sample_supported_true_physical_step
end
end JSP960.CriticalQuery.FixedSample

