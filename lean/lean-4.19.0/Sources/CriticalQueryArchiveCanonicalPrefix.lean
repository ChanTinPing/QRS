module

public import CriticalQueryTrueProcessedEnergyTail
public import CriticalQueryArchiveWidth
@[expose] public section

/-! Every boundary of the recorded cohort archive is at the corresponding
canonical preaction cursor. In particular, the archive borrows the width
bound of the same physical exploration, rather than a different sample. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable TrueChronology
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem RecordedFIFO.canonical_prefix_state
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {Start F : LiveState V} {pre : List (Observation V)}
    {a : List (Option (V×List V))} (rec : RecordedFIFO G S Start pre a F)
    (post : List (Observation V)) (b : List (Option (V×List V)))
    (T : CanonicalCursor V) (hStart : Start=T.state)
    (hInv : liveInvariant G S T.state)
    (hQuota : T.quota=(S∩T.state.unseen).card)
    (hTape : canonicalCohortTrace G T ((pre++post).map fifoArrival)=a++b) :
    F=(canonicalAt G T ((pre++post).map fifoArrival) pre.length).state := by
  induction rec generalizing T with
  | nil _ => simpa only [List.nil_append,List.length_nil,canonicalAt] using hStart
  | pop U F x old hx born hn hb ys tape tail ih =>
    have hx' : T.state.queue.current=x::old := hStart ▸ hx
    have hb' : born.toFinset=children G x T.state.unseen S := hStart ▸ hb
    let H := born.toFinset
    let D := hostHits G x T.state.unseen
    let q := canonicalAdvance G T (some (.inl H))
    have hStamp : H.toList=born := by
      simp only [List.cons_append,List.map_cons,canonicalCohortTrace,canonicalStamp,hx',
        fifoArrival,List.cons.injEq,Option.some.injEq,Prod.mk.injEq,true_and] at hTape
      exact hTape.1
    have hTail : canonicalCohortTrace G q ((ys++post).map fifoArrival)=tape++b := by
      simp only [List.cons_append,List.map_cons,canonicalCohortTrace,canonicalStamp,hx',
        fifoArrival,List.cons.injEq] at hTape
      exact hTape.2
    have hQuota' : q.quota=(S∩q.state.unseen).card := by
      have he := (canonical_observed_pop G S T hQuota x old hx').2.2
      rw [←hb'] at he
      exact he
    have hNext : q.state=actualPop G U x born := by
      have hh : H=S∩D := hb'
      have hDH : D⊆T.state.unseen := filter_subset _ _
      have hDiff : T.quota-H.card=(S∩(T.state.unseen\D)).card := by
        rw [hQuota, hh, intersection_quota_batch S T.state.unseen D hDH]
      have hPop : H⊆D ∧ H.card≤T.quota ∧ T.quota-H.card≤(T.state.unseen\D).card := by
        refine ⟨hh.symm ▸ inter_subset_right,?_,hDiff.symm ▸ card_le_card inter_subset_right⟩
        rw [hQuota,hh]
        exact card_le_card (inter_subset_inter Subset.rfl hDH)
      change (canonicalAdvance G T (some (.inl H))).state=actualPop G U x born
      rw [hStart]
      have hPop' : H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
          T.quota-H.card≤(T.state.unseen\hostHits G x T.state.unseen).card := hPop
      simp only [canonicalAdvance,hx',dite_eq_left hPop',hStamp]
    have hInv' : liveInvariant G S q.state := by
      rw [hNext]
      exact pop_invariant G S U (hStart.symm ▸ hInv) x old hx born hn hb
    exact ih q hNext.symm hInv' hQuota' hTail
  | restart U F x hx hin hdiff ys tape tail ih =>
    have hE : active T.state.queue=[] := hStart ▸ hx
    have hx' : T.state.queue.current=[] := (List.append_eq_nil_iff.mp hE).1
    have hIn : x∈S∩T.state.unseen := hStart ▸ hin
    let q := canonicalAdvance G T (some (.inr x))
    have hTail : canonicalCohortTrace G q ((ys++post).map fifoArrival)=tape++b := by
      simp only [List.cons_append,List.map_cons,canonicalCohortTrace,canonicalStamp,hx',
        fifoArrival,List.cons.injEq] at hTape
      exact hTape.2
    have hQuota' : q.quota=(S∩q.state.unseen).card :=
      (canonical_observed_root G S T hInv hQuota x hIn hE).2.2
    have hNext : q.state=actualRestart U x := by
      have hQ' : 0<T.quota := hQuota ▸ card_pos.mpr ⟨x,hIn⟩
      have hR : T.quota-1=(S∩T.state.unseen.erase x).card := by
        rw [hQuota,intersection_quota_restart S T.state.unseen x hIn]
      have hOk : x∈T.state.unseen ∧ 0<T.quota ∧ T.quota-1≤(T.state.unseen.erase x).card :=
        ⟨(mem_inter.mp hIn).2,hQ',hR.symm ▸ card_le_card inter_subset_right⟩
      change (canonicalAdvance G T (some (.inr x))).state=actualRestart U x
      rw [hStart]
      simp only [canonicalAdvance,hx',dite_eq_left hOk]
    have hInv' : liveInvariant G S q.state := by
      rw [hNext]
      exact restart_invariant G S U (hStart.symm ▸ hInv) hx x hin hdiff
    exact ih q hNext.symm hInv' hQuota' hTail

#print axioms RecordedFIFO.canonical_prefix_state
end
end JSP960.CriticalQuery.FixedSample
