module

public import TrueFourCycleNativeLateGroupedOrdinal
@[expose] public section

/-! Apply the grouped ordering to actual eager query tapes.
A selector-only discrepancy yields an actual physical-selected
eager consultation of the precise pivot type through another
logical owner. This is the alias incident required by the joint
late first-extra chart, not a hypothetical catalogue entry. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
noncomputable section

inductive OrdinalPivotSelector where
  | full (swap : Bool)
  | threshold (after : Bool)

def OrdinalPivotSelector.pick {Q : Type*} {d : ℕ} (s : OrdinalPivotSelector)
    (num : Q≃Fin d) (k : Q) : Q→Bool :=
  match s with
  | .full b => scopedFullSelector num (num k) b
  | .threshold false => scopedPrefixSelector num (num k).val
  | .threshold true => scopedPrefixSelector num ((num k).val+1)

theorem grouped_ordinal_pick_of_read_without_pivot_alias {P Q : Type*} [Fintype Q]
    {m d : ℕ} (raw : Q→P) (phys : P≃Fin m) (localOrd : Q≃Fin d) (s : OrdinalPivotSelector)
    (q a : Q) (h : raw q≠raw a∨q=a) :
    s.pick (groupedClockOrdinal raw phys localOrd) a q=s.pick phys (raw a) (raw q) := by
  have hh := grouped_clock_ordinal_selectors_agree_outside_alias raw phys localOrd q a h
  cases s with
  | full b => exact hh.1 b
  | threshold b =>
    cases b
    · exact hh.2.1
    · exact hh.2.2

set_option maxHeartbeats 3100000 in
theorem physical_selector_scanner_flip_has_genuine_other_owner_read
    {P Q O C : Type*} [Fintype Q] {m d : ℕ}
    (raw : Q→P) (phys : P≃Fin m) (localOrd : Q≃Fin d)
    (s : OrdinalPivotSelector) (key : O→Q) (cat : C→List O) (next : O→C)
    (x : Q×Bool→ℝ) (a : Q) (k : ℕ) (c : C) (t : ℝ) :
    let g : O→ℝ := fun o=>x (key o,s.pick phys (raw a) (raw (key o)))
    let h : O→ℝ := fun o=>x (key o,s.pick (groupedClockOrdinal raw phys localOrd) a (key o))
    (timed g cat next k c t).2≠(timed h cat next k c t).2 →
    ∃ o∈reads (timed g cat next k c t).1,raw (key o)=raw a ∧ key o≠a := by
  classical
  intro g h hDiff
  have hPhys := timed_reads g cat next k c t
  have hLogical := timed_reads h cat next k c t
  by_contra! hn
  have hReads (o : O) (ho : o∈((scanner (cat∘next) k t (cat c)).run g).1) :
      g o=h o := by
    have h₁ : o∈reads (timed g cat next k c t).1 := by
      have hh : reads (timed g cat next k c t).1=((scanner (cat∘next) k t (cat c)).run g).1 :=
        congrArg Prod.fst hPhys
      rwa [hh]
    have hE : raw (key o)≠raw a ∨ key o=a := by
      by_cases he : raw (key o)=raw a
      · exact .inr (hn o h₁ he)
      · exact .inl he
    have hh := grouped_ordinal_pick_of_read_without_pivot_alias raw phys localOrd s (key o) a hE
    exact congrArg (fun b=>x (key o,b)) hh.symm
  have hAll := run_congr_on_reads (scanner (cat∘next) k t (cat c)) g h (fun o ho=>(hReads o ho).symm)
  exact hDiff ((congrArg Prod.snd hPhys).trans ((congrArg Prod.snd hAll.symm).trans
    (congrArg Prod.snd hLogical).symm))

end
end JSP960.TrueFourCycle
