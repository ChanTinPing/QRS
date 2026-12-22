module

public import CriticalQueryCanonicalPathLaw
public import CriticalQueryExceptionalCenters
@[expose] public section

/-!
# True canonical quota at the end of a realized finite prefix
The scheduler cannot exhaust before r genuine processing steps merely
because its queue is empty. A retained sample vertex remains to force
as a restart whenever the processed set is still smaller than r.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem canonical_final_cursor (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (ys : List (Observation V)) (hT : canonicalTrace G T ys) (hF : feasible T.state.unseen T.quota ys) :
    ((finalCanonical G T ys).state.unseen,(finalCanonical G T ys).quota)=
      traceCursor T.state.unseen T.quota ys := by
  induction ys generalizing T with
  | nil => simp [finalCanonical,traceCursor]
  | cons y ys ih =>
    let U := canonicalAdvance G T (fifoArrival y)
    have he := ih U hT.2
    have hMode := hT.1
    cases y with
    | batch B H =>
      obtain ⟨x,old,hX,rfl⟩ := hMode
      simp only [feasible] at hF
      have hYes : H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
          T.quota-H.card≤(T.state.unseen\hostHits G x T.state.unseen).card :=
        ⟨hF.2.1,hF.2.2.1,hF.2.2.2.2.1⟩
      simp only [U,fifoArrival,canonicalAdvance,hX,dite_eq_left hYes,actualPop] at he
      change ((finalCanonical G U ys).state.unseen,(finalCanonical G U ys).quota)=_
      simp only [U,fifoArrival,canonicalAdvance,hX,dite_eq_left hYes,traceCursor]
      exact he hF.2.2.2.2.2
    | restart x =>
      have hX : T.state.queue.current=[] := hMode
      have hPos : 0<T.quota := by
        cases hq : T.quota with
        | zero => simp [feasible,hq] at hF
        | succ k => omega
      have hq : T.quota=(T.quota-1)+1 := by omega
      have hStep : x∈T.state.unseen ∧ T.quota-1≤(T.state.unseen.erase x).card ∧
         feasible (T.state.unseen.erase x) (T.quota-1) ys := by
        nth_rw 1 [hq] at hF
        exact hF
      have hYes : x∈T.state.unseen ∧ 0<T.quota ∧ T.quota-1≤(T.state.unseen.erase x).card :=
        ⟨hStep.1,hPos,hStep.2.1⟩
      simp only [U,fifoArrival,canonicalAdvance,hX,dite_eq_left hYes,actualRestart] at he
      change ((finalCanonical G U ys).state.unseen,(finalCanonical G U ys).quota)=_
      simp only [U,fifoArrival,canonicalAdvance,hX,dite_eq_left hYes,traceCursor]
      exact he hStep.2.2

omit [Fintype V] in
theorem live_canonical_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (T : CanonicalCursor V) (hT : liveInvariant G S T.state)
    (hQ : T.quota=(S∩T.state.unseen).card) (hCard : T.state.processed.card<S.card) :
    canonicalArrival T≠.inactive := by
  cases hC : T.state.queue.current with
  | cons x old => simp [canonicalArrival,hC]
  | nil =>
    have hn : T.state.queue.next=[] := hT.2.2.2.2.2.2.2 hC
    have ha : oldActive T.state=∅ := by simp [oldActive,active,hC,hn]
    have hs : S⊆T.state.processed ∪ T.state.unseen := by
      simpa only [ha,union_empty] using hT.2.2.2.2.2.1
    have hx : (S∩T.state.unseen).Nonempty := by
      by_contra! hn'
      have hsD : S⊆T.state.processed := by
        intro x hx
        rcases mem_union.mp (hs hx) with hD|hU
        · exact hD
        · have hmem : x ∈ S ∩ T.state.unseen := mem_inter.mpr ⟨hx,hU⟩
          rw [hn'] at hmem
          exact (Finset.notMem_empty _ hmem).elim
      exact (not_le.mpr hCard) (card_le_card hsD)
    obtain ⟨x,hx⟩ := hx
    have he : T.state.unseen.Nonempty ∧ 0<T.quota :=
      ⟨⟨x,(mem_inter.mp hx).2⟩,by rw [hQ]; exact card_pos.mpr ⟨x,hx⟩⟩
    simp only [canonicalArrival,hC,dite_eq_left he,ne_eq]
    intro h
    cases h

omit [Fintype V] in
theorem short_feasible_canonical_never_exhausts (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (ys : List (Observation V))
    (hT : canonicalTrace G (initCanonical P r hr) ys) (hF : feasible P r ys) (hLen : ys.length<r) :
    canonicalArrival (finalCanonical G (initCanonical P r hr) ys)≠.inactive := by
  obtain ⟨S,hm,C,hEnd,hObs⟩ := canonical_true_chronology G P r hr ys hT hF
  have hC := C.processed_card ys.length le_rfl
  rw [hEnd] at hC
  obtain ⟨S',hm',hRun⟩ := initial_canonical_genuine_replay G P r hr ys hT hF
  -- For the quota and terminal cardinal use one and the same replay S'.
  have hInv' := hRun.invariant G S' (initial_invariant G P S' (mem_powersetCard.mp hm').1)
  have hEq := hRun.cursor G S'
  have hE : S'∩P=S' := inter_eq_left.mpr (mem_powersetCard.mp hm').1
  change traceCursor P (S'∩P).card ys= _ at hEq
  rw [hE,(mem_powersetCard.mp hm').2] at hEq
  have hCursor := canonical_final_cursor G (initCanonical P r hr) ys hT hF
  rw [show traceCursor (initCanonical P r hr).state.unseen (initCanonical P r hr).quota ys=
    traceCursor P r ys from rfl,hEq] at hCursor
  exact live_canonical_nonempty G S' _ hInv' (congrArg Prod.snd hCursor)
    (by rw [(mem_powersetCard.mp hm').2]; exact hC.trans_lt hLen)

#print axioms short_feasible_canonical_never_exhausts
end
end JSP960.CriticalQuery.FixedSample
