module

public import CriticalQueryActualCohortCaps
public import CriticalQueryActualCohortPropagation
@[expose] public section

/-!
# The same real cohort book inherits prior actual width bounds
One cannot infer the width of past complete cohorts from the current
physical queue alone. This theorem explicitly transports the pathwise
width event to every archived cohort used in the score propagation.
-/
namespace JSP960.CriticalQuery.FixedSample
open FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}

def RecordedWidthGood (T F : LiveState V) (ys : List (Observation V))
    (tape : List (Option (V×List V))) (W : ℕ) : Prop :=
  ∀ U : LiveState V, ∀ left right pre post, ys=left++right → tape=pre++post →
    RecordedFIFO G S T left pre U→RecordedFIFO G S U right post F→(active U.queue).length≤W

theorem RecordedFIFO.cohort_book_on_width_event
    {T F : LiveState V} {ys : List (Observation V)} {tape : List (Option (V×List V))}
    (h : RecordedFIFO G S T ys tape F)
    (W : ℕ) (hW : RecordedWidthGood (G:=G) (S:=S) T F ys tape W) (C : CohortBook T.queue)
    (hC : ArchiveWidthCap C W) :
    ∃ book : CohortBook F.queue, componentBatches book=trailingPops (componentBatches C) tape ∧
      ArchiveWidthCap book W := by
  induction h with
  | nil => exact ⟨C,rfl,hC⟩
  | pop T F x old hx born hn hb ys tape tail ih =>
    let U := actualPop G T x born
    let O := Observation.batch (hostHits G x T.unseen) born.toFinset
    let e : Option (V×List V) := some (x,born)
    have hN : (active U.queue).length≤W :=
      hW U [O] ys [e] tape rfl rfl (.pop T U x old hx born hn hb [] [] (.nil U)) tail
    have hW' : RecordedWidthGood (G:=G) (S:=S) U F ys tape W := by
      intro X left right a b hy hb' hL hR
      exact hW X (O::left) right (e::a) b (by simp only [O,List.cons_append,hy])
        (by simp only [e,List.cons_append,hb']) (.pop T X x old hx born hn hb left a hL) hR
    let book := recordPop T.queue C x old born hx
    have hB : ArchiveWidthCap book W := archiveWidth_record _ C _ _ _ hx W hC hN
    obtain ⟨C',hEq,hCap⟩ := ih hW' book hB
    refine ⟨C',?_,hCap⟩
    erw [hEq,show componentBatches book=componentBatches C++[(x,born)] from
      componentBatches_recordPop _ C _ _ _ hx,trailingPops_cons]
  | restart T F x hE hx hd ys tape tail ih =>
    let U := actualRestart T x
    let O := Observation.restart x
    have hN : (active U.queue).length≤W :=
      hW U [O] ys [none] tape rfl rfl (.restart T U x hE hx hd [] [] (.nil U)) tail
    have hW' : RecordedWidthGood (G:=G) (S:=S) U F ys tape W := by
      intro X left right a b hy hb' hL hR
      exact hW X (O::left) right (none::a) b (by simp only [O,List.cons_append,hy])
        (by simp only [List.cons_append,hb']) (.restart T X x hE hx hd left a hL) hR
    obtain ⟨C',hEq,hCap⟩ := ih hW' (beginCohortBook x) (archiveWidth_root x W hN)
    exact ⟨C',by erw [hEq,componentBatches_begin,trailingPops_cons],hCap⟩

theorem actual_capped_cohort_book {P : Finset V}
    {F : LiveState V} {ys : List (Observation V)} {tape : List (Option (V×List V))}
    (record : RecordedFIFO G S (initialState P) ys tape F)
    (W : ℕ) (hW : RecordedWidthGood (G:=G) (S:=S) (initialState P) F ys tape W) :
    ∃ book : CohortBook F.queue, componentBatches book=trailingPops [] tape ∧ ArchiveWidthCap book W :=
  record.cohort_book_on_width_event W hW emptyCohortBook (archiveWidth_empty W)

#print axioms actual_capped_cohort_book
end
end JSP960.CriticalQuery.FixedSample
