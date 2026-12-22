module

public import CriticalQueryTrueFIFOState
@[expose] public section

/-!
# Sampled FIFO is the same transcript used by the uniform fixed-size law
A genuine run from a retained sample has the exact residual population
and exact remaining positive quota after every prefix. It cannot quietly
consume a label twice, or observe an unchecked concealed coordinate.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
variable {V : Type*} [DecidableEq V]

inductive TrueBFSStep (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    LiveState V → Observation V → LiveState V → Prop
  | pop (T : LiveState V) (x : V) (old : List V) (h : T.queue.current=x::old)
      (born : List V) (hn : born.Nodup) (hb : born.toFinset=children G x T.unseen S) :
      TrueBFSStep G S T (.batch (hostHits G x T.unseen) born.toFinset) (actualPop G T x born)
  | restart (T : LiveState V) (x : V) (h : active T.queue=[])
      (hx : x∈S∩T.unseen) (hd : x∉T.processed) :
      TrueBFSStep G S T (.restart x) (actualRestart T x)

inductive TrueBFSRun (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    LiveState V → List (Observation V) → LiveState V → Prop
  | nil (T : LiveState V) : TrueBFSRun G S T [] T
  | cons (T U F : LiveState V) (y : Observation V) (ys : List (Observation V))
      (h : TrueBFSStep G S T y U) (hs : TrueBFSRun G S U ys F) :
      TrueBFSRun G S T (y::ys) F

theorem TrueBFSStep.invariant (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T U : LiveState V} {y : Observation V} (hy : TrueBFSStep G S T y U)
    (ht : liveInvariant G S T) : liveInvariant G S U := by
  cases hy with
  | pop x old h born hn hb => exact pop_invariant G S T ht x old h born hn hb
  | restart x h hx hd => exact restart_invariant G S T ht h x hx hd

theorem TrueBFSRun.invariant (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {ys : List (Observation V)} (hs : TrueBFSRun G S T ys F)
    (ht : liveInvariant G S T) : liveInvariant G S F := by
  induction hs with
  | nil => exact ht
  | cons T U F y ys hy hys ih => exact ih (hy.invariant G S ht)

theorem intersection_quota_batch (S U B : Finset V) (hBU : B⊆U) :
    (S∩(U\B)).card=(S∩U).card-(S∩B).card := by
  have he : S∩(U\B)=(S∩U)\(S∩B) := by
    ext x
    simp only [mem_inter,mem_sdiff]
    tauto
  rw [he, card_sdiff, inter_eq_left.mpr (inter_subset_inter Subset.rfl hBU)]

theorem intersection_quota_restart (S U : Finset V) (x : V) (hx : x∈S∩U) :
    (S∩U.erase x).card=(S∩U).card-1 := by
  have he : S∩U.erase x=(S∩U).erase x := by
    ext z
    simp only [mem_inter,mem_erase]
    tauto
  rw [he,card_erase_of_mem hx]

theorem TrueBFSRun.cursor (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {ys : List (Observation V)} (hs : TrueBFSRun G S T ys F) :
    traceCursor T.unseen (S∩T.unseen).card ys = (F.unseen,(S∩F.unseen).card) := by
  induction hs with
  | nil => rfl
  | cons T U F y ys hy hys ih =>
    cases hy with
    | pop x old h born hn hb =>
      simp only [traceCursor,actualPop] at ih ⊢
      have hh := intersection_quota_batch S T.unseen (hostHits G x T.unseen) (filter_subset _ _)
      rw [hb] 
      change traceCursor _ ((S∩T.unseen).card-(S∩hostHits G x T.unseen).card) ys = _
      rw [← hh]
      exact ih
    | restart x h hx hd =>
      simp only [traceCursor,actualRestart] at ih ⊢
      rw [← intersection_quota_restart S T.unseen x hx]
      exact ih

#print axioms TrueBFSRun.invariant
#print axioms TrueBFSRun.cursor
end JSP960.CriticalQuery.FixedSample
