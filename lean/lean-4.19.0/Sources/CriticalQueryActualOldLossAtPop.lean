module

public import CriticalQueryActualProcessedReplay
public import CriticalQueryActualOldHostLossWitness
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def ordinalHostOldLoss (G : SimpleGraph V) [DecidableRel G.Adj] (L : List V) (d : V)
    (p : ℕ) : ℕ :=
  TrueChronology.oldHistoryLoss G univ (L.take p).toFinset (L.getD p d)

theorem ordinal_host_old_loss_ignores_later_births (G : SimpleGraph V) [DecidableRel G.Adj]
    (L tail : List V) (d : V) (p : ℕ) (hp : p<L.length) :
    ordinalHostOldLoss G (L++tail) d p=ordinalHostOldLoss G L d p := by
  rw [ordinalHostOldLoss,ordinalHostOldLoss,List.take_append_of_le_length hp.le,
    List.getD_eq_getElem?_getD,List.getElem?_append_left hp,List.getD_eq_getElem?_getD]

omit [Fintype V] [DecidableEq V] in
theorem chronological_births_prefix_of_replay {W : ℕ} (n : ℕ)
    (h : List (IntegerAction W×OrderedArrival W V)) (z : Path (IntegerAction W×OrderedArrival W V) n) :
    ∃ tail,chronologicalOrderedBirths (finalHistory n h z)=chronologicalOrderedBirths h++tail := by
  induction n generalizing h with
  | zero => exact ⟨[],(List.append_nil _).symm⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (z.1::h) z.2
    exact ⟨orderedArrivalBirthList z.1.2++t,ht.trans (List.append_assoc _ _ _)⟩

theorem actual_supported_pop_old_loss_from_final_labels
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (x : V) (ys : List V)
    (hAl : physicalCountOrdinalAligned G T W d h)
    (hP : physicalProcessedOrdinals G T W h)
    (hQ : ordinalQueueSuffix (ordinalFromCounts (h.map Prod.fst)) (ordinalPopCount (h.map Prod.fst)))
    (hNow : (orderedFineCursor G T W h).state.queue.current=x::ys)
    (n : ℕ) (z : Path (IntegerAction W×OrderedArrival W V) n) :
    let p := ordinalPopCount (h.map Prod.fst)
    let L := chronologicalOrderedBirths (finalHistory n h z)
    p<L.length ∧
      TrueChronology.oldHistoryLoss G univ (orderedFineCursor G T W h).state.processed x=
        ordinalHostOldLoss G L d p := by
  let p := ordinalPopCount (h.map Prod.fst)
  let L0 := chronologicalOrderedBirths h
  obtain ⟨hL,hX⟩ := physical_old_labels_at_parent G T W d h x ys hAl hQ hNow
  obtain ⟨rest,hR⟩:=chronological_births_prefix_of_replay n h z
  dsimp only
  rw [hR,ordinal_host_old_loss_ignores_later_births G L0 rest d p hL]
  refine ⟨lt_of_lt_of_le hL (by simp),?_⟩
  exact congrArg (TrueChronology.oldHistoryLoss G univ (L0.take p).toFinset) hX.symm |>
    fun H=>by rw [hP.2]; exact H

#print axioms actual_supported_pop_old_loss_from_final_labels
end
end JSP960.CriticalQuery.FixedSample
