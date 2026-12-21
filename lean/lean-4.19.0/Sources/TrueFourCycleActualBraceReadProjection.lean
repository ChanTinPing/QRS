module

public import TrueFourCycleOwnedNoConflict
@[expose] public section

/-! The six compiled signed raw scans have exactly the eager physical
reads in the combined chronological geometry. The replica address is
retained by the compiler; only this comparison projects it away. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline FirstRead
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

private theorem full_pivot_raw_exact {O : Type*} {d : ℕ} (kind : O → Fin d)
    (i : Fin d) (x : RawTwoTape d) (o : O) :
    x (kind o,pivotSlot kind i o) = hybrid (pointSwap i x) d (kind o) := by
  unfold hybrid
  rw [if_pos (kind o).isLt,pointSwap_apply]
  unfold pivotSlot
  by_cases h : kind o = i
  · simp only [h,if_true,pointSwapIndex,Equiv.swap_apply_left]
  · rw [if_neg h,pointSwapIndex,Equiv.swap_apply_of_ne_of_ne]
    · intro he; exact h (congrArg Prod.fst he)
    · intro he; exact h (congrArg Prod.fst he)

theorem compiled_active_passive_physical_read_projection {O : Type*} {d : ℕ}
    (kind : O → Fin d) (i : Fin d) (x : RawTwoTape d) (F G H : Program O ℝ Bool) :
    (((compiledActivePassiveBits kind i F G H).run (x ∘ rawKey kind)).1.map Prod.fst) =
      ((F.run (hybrid x d ∘ kind)).1 ++
       (F.run (hybrid (pointSwap i x) d ∘ kind)).1 ++
       (G.run (hybrid x (i.val+1) ∘ kind)).1 ++
       (G.run (hybrid x i.val ∘ kind)).1 ++
       (H.run (hybrid x (i.val+1) ∘ kind)).1 ++
       (H.run (hybrid x i.val ∘ kind)).1) := by
  have h0 (o : O) : x (kind o,false) = hybrid x d (kind o) := by simp [hybrid,(kind o).isLt]
  unfold compiledActivePassiveBits
  simp only [run_bind,logicalBoolPlane,run_relabelProgram,List.map_append,List.map_map,rawKey,
    Function.comp_def,Program.run,List.append_nil,h0,full_pivot_raw_exact,hybridSlot,hybrid,
    List.map_id_fun,List.append_assoc]
  simp

private theorem queryClock_kind_eq {O C : Type*} {g : Graph} {os : List Offer}
    {d : ℕ} {S : Finset Offer} (P : Presentation O C g os)
    (label : Fin d ≃ S) (kind : O → Fin d)
    (hL : ∀ o, (label (kind o)).val = P.kind o) (x : Fin d → ℝ) :
    queryClock label x ∘ P.kind = x ∘ kind := by
  funext o
  change queryClock label x (P.kind o) = x (kind o)
  rw [← hL o]
  simp [queryClock,rosterClock]

theorem actual_mixed_brace_trace_exact_read_projection {O C : Type*} {g : Graph} {os : List Offer}
    {d : ℕ} {S : Finset Offer} (P : Presentation O C g os)
    (label : Fin d ≃ S) (kind : O → Fin d) (hL : ∀ o, (label (kind o)).val = P.kind o)
    (i : Fin d) (x : RawTwoTape d) (a b c : C) (t₁ t₂ t₃ : ℝ) (k : ℕ) :
    let F := scanner (P.catalog ∘ P.next) k t₁ (P.catalog a)
    let G := scanner (P.catalog ∘ P.next) k t₂ (P.catalog b)
    let H := scanner (P.catalog ∘ P.next) k t₃ (P.catalog c)
    ((compiledActivePassiveBits kind i F G H).run (x ∘ rawKey kind)).1.map Prod.fst =
      reads (mixedTrace P k (mixedActualBraceJobs P label i x a b c t₁ t₂ t₃)) := by
  dsimp only
  rw [compiled_active_passive_physical_read_projection]
  simp only [mixedTrace,mixedActualBraceJobs,mixedJobTrace,reads_append,List.append_nil,
    queryClock_kind_eq P label kind hL,List.append_assoc]
  have hOne (f : O → ℝ) (c : C) (t : ℝ) :
      reads (timed f P.catalog P.next k c t).1 =
        ((scanner (P.catalog ∘ P.next) k t (P.catalog c)).run f).1 :=
    congrArg Prod.fst (timed_reads f P.catalog P.next k c t)
  simp only [hOne]

end
end JSP960.TrueFourCycle

