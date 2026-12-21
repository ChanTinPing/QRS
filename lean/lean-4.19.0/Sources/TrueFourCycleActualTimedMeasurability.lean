module

public import TrueFourCycleNativeSeedSignedSix
public import BookJointSurvivalTranscriptMeasurable
@[expose] public section

/-! Genuine transcript measurability, including the invocation
markers used for physical enrollment (eager reads alone would not
determine the scaffold). -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open MeasureTheory
open scoped List
noncomputable section

variable {X O C : Type*} [MeasurableSpace X] [Fintype O] [Countable C]

theorem actual_mixed_trace_measurable {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (k : ℕ) (Js : List (X→MixedJob O C ℝ))
    (hGet : ∀ J ∈ Js, ∀ o, Measurable (fun x => (J x).get o))
    (hRoot : ∀ J∈Js,∃ c,∀ x,(J x).root=c)
    (hCut : ∀ J∈Js,Measurable (fun x => (J x).cutoff)) :
    MeasurableFibers (fun x => mixedTrace P k (Js.map (fun J => J x))) := by
  induction Js with
  | nil => exact MeasurableFibers.const []
  | cons J Js ih =>
    obtain ⟨c,hc⟩ := hRoot J (by simp)
    have hJ := (timed_fibers (fun x => (J x).get) (hGet J (by simp)) P.catalog P.next
      k c (fun x => (J x).cutoff) (hCut J (by simp))).comp Prod.fst
    have hRest := ih
      (fun L hL => hGet L (List.mem_cons_of_mem _ hL))
      (fun L hL => hRoot L (List.mem_cons_of_mem _ hL))
      (fun L hL => hCut L (List.mem_cons_of_mem _ hL))
    have hh := hJ.select (fun ys x => ys++mixedTrace P k (Js.map (fun L => L x)))
      (fun ys => hRest.comp (fun zs => ys++zs))
    convert hh using 1
    funext x
    simp only [List.map_cons,mixedTrace,mixedJobTrace,Function.comp_apply,hc x]

end
end JSP960.TrueFourCycle

