module

public import CriticalQueryActualCohortIntervals
public import CriticalQueryActualCoarseCaps
@[expose] public section

/-!
# Actual batch lengths and archived-width caps for signed cohort tests
Every retained child is a real sampled neighbor of its actual pop
parent. Full archives were an active queue at their first promotion.
-/
namespace JSP960.CriticalQuery.FIFO
noncomputable section
variable {V : Type*}

def ArchiveWidthCap {Q : Queue V} (C : CohortBook Q) (W : ℕ) : Prop :=
  ∀ j ≤ C.history.length,(cohortFull C.seed (C.history.drop j)).length≤W

theorem archiveWidth_empty (W : ℕ) : ArchiveWidthCap (emptyCohortBook (V:=V)) W := by
  intro j hj
  simp [emptyCohortBook,cohortFull]

theorem archiveWidth_root (x : V) (W : ℕ) (hW : (active (afterRestart 0 x)).length≤W) :
    ArchiveWidthCap (beginCohortBook x) W := by
  intro j hj
  simpa [beginCohortBook,cohortFull,fifo_exact_restart] using hW

theorem archiveWidth_record (Q : Queue V) (C : CohortBook Q)
    (x : V) (old born : List V) (hx : Q.current=x::old) (W : ℕ)
    (hC : ArchiveWidthCap C W) (hW : (active (afterPop Q born)).length≤W) :
    ArchiveWidthCap (recordPop Q C x old born hx) W := by
  cases Q with
  | mk gen curr next =>
    change curr=x::old at hx
    subst curr
    cases old with
    | nil =>
      intro j hj
      cases j with
      | zero =>
        change (childList (C.scanned++[(x,born)])).length≤W
        rw [childList_append,←C.next_full]
        simpa [childList,active,afterPop] using hW
      | succ j =>
        change (cohortFull C.seed (C.history.drop j)).length≤W
        apply hC j
        have hJ : j+1≤((C.scanned++[(x,born)])::C.history).length := hj
        simpa only [List.length_cons,Nat.succ_le_succ_iff] using hJ
    | cons y rest =>
      intro j hj
      exact hC _ hj

end
end JSP960.CriticalQuery.FIFO

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem RecordedFIFO.true_batch_scan_cap (G : SimpleGraph V) [DecidableRel G.Adj] (P S : Finset V)
    (hS : S⊆P) (M : ℕ) (hM : ∀ x∈P,(hostHits G x S).card≤M)
    {T F : LiveState V} {ys : List (Observation V)} {tape : List (Option (V×List V))}
    (h : RecordedFIFO G S T ys tape F) (hT : liveInvariant G S T) :
    ∀ b : V×List V,some b∈tape→b.2.length≤M := by
  induction h with
  | nil => simp
  | pop T F x old hx born hn hb ys tape hs ih =>
    intro b hB
    rcases List.mem_cons.mp hB with he|he
    · have hb0 : b=(x,born) := Option.some.inj he
      rw [hb0]
      have hx' : x∈active T.queue := by simp [active,hx]
      have hXS : x∈S := hT.2.1 (List.mem_toFinset.mpr hx')
      have hSub : born.toFinset⊆hostHits G x S := by
        rw [hb]
        intro y hy
        exact mem_filter.mpr ⟨(mem_inter.mp hy).1,(mem_filter.mp (mem_inter.mp hy).2).2⟩
      have hC := card_le_card hSub
      rw [List.toFinset_card_of_nodup hn] at hC
      exact hC.trans (hM x (hS hXS))
    · exact ih (pop_invariant G S T hT x old hx born hn hb) b he
  | restart T F x hQ hx hd ys tape hs ih =>
    intro b he
    have hE : some b∈tape := by simpa only [List.mem_cons,reduceCtorEq,false_or] using he
    exact ih (restart_invariant G S T hT hQ x hx hd) b hE

theorem actual_cohort_batch_length_cap (G : SimpleGraph V) [DecidableRel G.Adj] (P S : Finset V)
    (hS : S⊆P) (M : ℕ) (hM : ∀ x∈P,(hostHits G x S).card≤M)
    {F : LiveState V} {ys : List (Observation V)} {tape : List (Option (V×List V))}
    (h : RecordedFIFO G S (initialState P) ys tape F) (C : CohortBook F.queue)
    (hC : componentBatches C=trailingPops [] tape)
    (grp : CohortBatches V) (hGrp : grp=C.scanned ∨ grp∈C.history) :
    ∀ elem∈grp,elem.2.length≤M := by
  intro elem he
  obtain ⟨prev,next,hSeg⟩ := component_prefix_is_tape_interval C tape hC grp grp [] hGrp (by simp)
  have hE : some elem∈tape := by
    rw [hSeg]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨elem,he,rfl⟩))
  exact h.true_batch_scan_cap G P S hS M hM (initial_invariant G P S hS) elem hE

#print axioms actual_cohort_batch_length_cap
end
end JSP960.CriticalQuery.FixedSample
