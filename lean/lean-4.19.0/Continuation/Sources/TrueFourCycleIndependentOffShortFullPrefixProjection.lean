module

public import TrueFourCycleIndependentOffShortActualAdmittedFibrePrice
public import BookSingleSurvivalPrefixMixture
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offTraceHostAt : (h j : ℕ) → Graph → PrefixTrace h → Graph
  | _,0,g,_=>g
  | 0,_+1,g,_=>g
  | h+1,j+1,g,w=>offTraceHostAt h j (advance g w.1) w.2

/-- Project from a genuinely complete guarded accepted prefix to an
earlier accepted state. The through-cut event is used only for
domination, never to change the earlier transition law. -/
theorem off_native_full_prefix_to_stopped_host
    (T : Finset Offer) (good : ℕ→Graph→Prop) (f : Graph→ℝ)
    (hf : ∀ G,0≤f G) (j : ℕ) :
    ∀ H i g,j≤H →
      mean (prefixLaw T H g)
        (fun w=>if traceGood good i g w then f (offTraceHostAt H j g w) else 0)≤
      guardedHostMean T good f j i g := by
  induction j with
  | zero =>
    intro H i g _
    by_cases hg : good i g
    · change _ ≤ if good i g then f g else 0
      rw [ite_eq_left hg]
      calc
        _ ≤ mean (prefixLaw T H g) (fun _=>f g) := by
          unfold mean
          apply Finset.sum_le_sum
          intro w hw
          apply mul_le_mul_of_nonneg_left _ ((prefixLaw T H g).weight_nonneg _ hw)
          simp only [offTraceHostAt]
          split <;> first | rfl | exact hf g
        _ = _ := by
          unfold mean
          rw [←Finset.sum_mul,(prefixLaw T H g).total,one_mul]
    · have hKill (w : PrefixTrace H) : ¬traceGood good i g w := by
        cases H with
        | zero => exact hg
        | succ H => exact fun h=>hg h.1
      change _ ≤ if good i g then f g else 0
      simp [hg,hKill,mean]
  | succ j ih =>
    intro H i g hj
    cases H with
    | zero => omega
    | succ H =>
      let F (a : Option Offer) (w : PrefixTrace H) : ℝ :=
        if traceGood good (h := H+1) i g ⟨a,w⟩ then
          f (offTraceHostAt (H+1) (j+1) g ⟨a,w⟩) else 0
      change mean (compoundLaw (liveChoice T g) (fun a=>prefixLaw T H (advance g a)))
        (fun w=>F w.1 w.2)≤_
      rw [compound_mean _ _ F,liveChoice_mean]
      by_cases hg : good i g
      · simp only [guardedHostMean,ite_eq_left hg]
        by_cases hL : (liveProposals T g).Nonempty
        · rw [ite_eq_left hL]
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply Finset.sum_le_sum
          intro a _
          simpa [F,traceGood,offTraceHostAt,hg,advance] using
            (ih H (i+1) (removeOffer g a) (by omega))
        · rw [ite_eq_right hL,Finset.not_nonempty_iff_eq_empty.mp hL]
          simp [F,traceGood,mean]
      · simp [guardedHostMean,hg,F,traceGood,mean]

end
end JSP960.TrueFourCycle
