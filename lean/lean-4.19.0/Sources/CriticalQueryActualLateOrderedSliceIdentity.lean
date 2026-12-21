module

public import CriticalQueryActualLateOrderedSampleKernel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem canonical_advance_unseen_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (z : Arrival (V:=V)) :
    (canonicalAdvance G T z).state.unseen⊆T.state.unseen := by
  cases hQ : T.state.queue.current <;> cases z with
  | none => simp [canonicalAdvance,hQ]
  | some z =>
    cases z <;> simp only [canonicalAdvance,hQ]
    all_goals try exact Subset.rfl
    all_goals split <;> first | exact erase_subset _ _ | exact sdiff_subset | exact Subset.rfl

omit [Fintype V] in
theorem ordered_advance_unseen_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (a : OrderedArrival W V) :
    (orderedCanonicalAdvance G W T a).state.unseen⊆T.state.unseen := by
  unfold orderedCanonicalAdvance
  split
  · dsimp only
    split
    · exact sdiff_subset
    · exact Subset.rfl
  · exact canonical_advance_unseen_subset G T _

omit [Fintype V] [DecidableEq V] in
theorem actual_ordered_sliceMean_congr
    (U : Finset V) (k : ℕ) (f g : Finset V→ℝ) (h : ∀ S∈U.powersetCard k,f S=g S) :
    sliceMean U k f=sliceMean U k g := by
  unfold sliceMean
  rw [sum_congr rfl h]

omit [Fintype V] in
theorem ordered_positive_pop_update
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (x : V) (old : List V) (hq : T.state.queue.current=x::old)
    (m : Fin (W+3)) (w : Path (Option V) m.val)
    (hAd : orderedDrawAdmissible (hostHits G x T.state.unseen) m.val w)
    (hm : m.val≤T.quota) (hR : T.quota-m.val≤(T.state.unseen\hostHits G x T.state.unseen).card) :
    let T' := orderedCanonicalAdvance G W T (orderedChildPayload m w)
    T'.state=actualPop G T.state x (drawnOrderList m.val w) ∧ T'.quota=T.quota-m.val := by
  obtain ⟨hn,hl,hS⟩ := ordered_draw_admissible_geometry _ _ _ hAd
  have hh : (drawnOrderFinset m.val w).card=m.val := by
    rw [drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hn,hl]
  have h := ordered_canonical_update_pop G W T x old m w hq
    ⟨hS,by rwa [hh],by rwa [hh]⟩
  refine ⟨h,?_⟩
  have hf : drawnOrderFinset m.val w⊆hostHits G x T.state.unseen ∧
      (drawnOrderFinset m.val w).card≤T.quota ∧
      T.quota-(drawnOrderFinset m.val w).card≤(T.state.unseen\hostHits G x T.state.unseen).card :=
    ⟨hS,by rwa [hh],by rwa [hh]⟩
  simp only [orderedCanonicalAdvance,hq,orderedChildPayload,dif_pos hf]
  rw [hh]

set_option maxHeartbeats 1200000 in
theorem ordered_actual_support_atom_slice_identity
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (hCap : ∀ x,(hostHits G x T.state.unseen).card≤W+2)
    (a : IntegerAction W×OrderedArrival W V)
    (ha : 0<(orderedActualStep G W (canonicalArrival T)).mass a) (f : Finset V→ℝ) :
    let T' := orderedCanonicalAdvance G W T a.2
    sliceMean T.state.unseen T.quota (fun S=>
      (trueOrderedSampleRow G W T S).mass a*f (S∩T'.state.unseen))=
      (orderedActualStep G W (canonicalArrival T)).mass a*sliceMean T'.state.unseen T'.quota f := by
  classical
  let U := T.state.unseen
  let M := orderedActualStep G W (canonicalArrival T)
  let T' := orderedCanonicalAdvance G W T a.2
  change sliceMean U T.quota (fun S=>(trueOrderedSampleRow G W T S).mass a*f (S∩T'.state.unseen))=
    M.mass a*sliceMean T'.state.unseen T'.quota f
  cases hQ : T.state.queue.current with
  | nil =>
    cases hK : T.quota with
    | zero =>
      have hn : ¬(T.state.unseen.Nonempty ∧ 0<T.quota) := by simp [hK]
      have hAct : canonicalArrival T=ArrivalAction.inactive := by simp [canonicalArrival,hQ,hn]
      have hM : M=dummy (none,none) := by
        unfold M
        rw [hAct]
        apply eqLaw_of_mass
        funext a
        simp [orderedActualStep,orderedActualCount,orderedCursorUpdate,arrivalLaw,integerArrival,join,dummy,mapLaw,pushMass,
          nilLaw,Fintype.sum_unique,Prod.ext_iff,arrivalPointLaw]
        split <;> simp_all [eq_comm]
      have h0 : a=(none,none) := by
        change 0<M.mass a at ha
        rw [hM] at ha
        by_cases hn' : a=(none,none)
        · exact hn'
        · have hz : (dummy (none,none) : FiniteLaw (IntegerAction W×OrderedArrival W V)).mass a=0 := by
            simp [dummy,hn']
          rw [hz] at ha
          exact False.elim ((lt_irrefl _) ha)
      have ht : T'=T := by simp only [T',h0,orderedCanonicalAdvance,hQ,eraseOrderArrival,canonicalAdvance]
      rw [hM,ht,h0,hK]
      simp [sliceMean,powersetCard_zero,trueOrderedSampleRow,hQ,dummy]
    | succ k =>
      have hK' : 0<T.quota := by rw [hK]; exact Nat.zero_lt_succ _
      obtain ⟨x,hx,he,h⟩:=ordered_actual_positive_root_update G T W hQ hK' a ha
      have hU : U.Nonempty := ⟨x,hx⟩
      have hQ' : canonicalArrival T=.root U hU := by
        have hOn : T.state.unseen.Nonempty ∧ 0<T.quota:=⟨hU,hK'⟩
        simp only [canonicalArrival,hQ,dif_pos hOn,U]
      have hUn : T'.state.unseen=U.erase x := congrArg LiveState.unseen h.1
      have hQt : T'.quota=k := by simpa only [hK,Nat.succ_sub_one] using h.2
      have hk : k≤(U.erase x).card := by rw [←hUn,←hQt]; exact T'.valid
      rw [hQt,hUn,he]
      have hh (S : Finset V) (hs : S⊆U) : S∩U.erase x=S.erase x := by
        ext z
        simp only [mem_inter,mem_erase]
        exact ⟨fun h=>⟨h.2.1,h.1⟩,fun h=>⟨h.2,h.1,hs h.2⟩⟩
      calc
        _=sliceMean U (k+1) (fun S=>if x∈S then (1/(S.card:ℝ))*f (S.erase x) else 0) := by
          apply actual_ordered_sliceMean_congr
          intro S hS
          rw [true_ordered_sample_root_atom G T W hQ S (mem_powersetCard.mp hS).1 x,
            hh S (mem_powersetCard.mp hS).1]
          by_cases h : x∈S <;> simp [h]
        _=_ := by
          unfold M
          rw [hQ']
          exact ordered_actual_root_atom_fresh_posterior G W U hU x hx k hk f
  | cons x old =>
    let B := hostHits G x U
    have hQ' : canonicalArrival T=.pop x U T.quota T.valid := by simp only [canonicalArrival,hQ,U]
    have hPos := ha
    rw [hQ'] at hPos
    obtain ⟨m,w,he,had,hm,hRest⟩:=ordered_actual_pop_supported_atom G W x U T.quota T.valid (hCap x) a hPos
    let H := drawnOrderFinset m.val w
    have hUpd := ordered_positive_pop_update G T W x old hQ m w had hm hRest
    have hUn : T'.state.unseen=U\B := by
      unfold T'
      rw [he]
      exact congrArg LiveState.unseen hUpd.1
    have hQt : T'.quota=T.quota-m.val := by
      unfold T'
      rw [he]
      exact hUpd.2
    rw [hQt,hUn,he]
    have hh (S : Finset V) (hs : S⊆U) : S∩(U\B)=S\B := by
      ext z
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hs h.1,h.2⟩⟩
    have hX := ordered_actual_pop_atom_with_fresh_posterior G W x U T.quota T.valid m w (hCap x) had hm hRest f
    have heq := (ordered_draw_admissible_geometry B m.val w had)
    have hSize : m.val≤H.card := by
      rw [show H=drawnOrderFinset m.val w from rfl,drawnOrderFinset_eq_list,
        List.toFinset_card_of_nodup heq.1,heq.2.1]
    calc
      _=sliceMean U T.quota (fun S=>if S∩B=H then (trueUniformOrderedDraw m.val H hSize).mass w*f (S\B) else 0) := by
        apply actual_ordered_sliceMean_congr
        intro S hS
        rw [true_ordered_sample_pop_atom G T W x old hQ (hCap x) S m w had,hh S (mem_powersetCard.mp hS).1]
        change (if S∩B=H then (trueUniformOrderedDraw m.val H hSize).mass w else 0)*f (S\B)=_
        by_cases h : S∩B=H <;> simp [h]
      _=_ := by unfold M; rw [hQ']; exact hX

#print axioms ordered_actual_support_atom_slice_identity
end
end JSP960.CriticalQuery.FixedSample

