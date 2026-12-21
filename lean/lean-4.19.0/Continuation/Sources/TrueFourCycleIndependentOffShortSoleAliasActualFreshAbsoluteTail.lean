module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshCellAbsoluteTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

abbrev offShortFreshActualOrientedCells (L : ℕ) :=
  (Fin (L+1)×Fin (L+1))×Bool

def offShortFreshActualIntegratedCell (L B : ℕ) (base : Offer)
    (cell : offShortFreshActualOrientedCells L) (N : ℕ)
    (z : PrefixTrace (lowerCommonSteps N)) : ℝ :=
  ∑ i∈range (lowerCommonSteps N),∫ dial in (0:ℝ)..1,
    (1-dial)*offShortFreshActualCellScore L B base cell.1.1.val cell.1.2.val cell.2 N i
      (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z) dial

/-- All ordered fresh cells of the short rectangle. The depth is common
to the cells, and the union argument is across fixed local types,
not across the growing number of accepted steps. -/
theorem off_short_fresh_actual_all_oriented_absolute_tail
    (L B : ℕ) (base : Offer) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      (ε*(N:ℝ)^(3/2:ℝ) <
        |∑ cell : offShortFreshActualOrientedCells L,
          offShortFreshActualIntegratedCell L B base cell N z|))) atTop (𝓝 0) := by
  let F := offShortFreshActualIntegratedCell L B base
  have hTail (R : Finset (offShortFreshActualOrientedCells L)) :
      ∀ ε : ℝ,0<ε→
      Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
        (ε*(N:ℝ)^(3/2:ℝ)< |∑ cell∈R,F cell N z|))) atTop (𝓝 0) := by
    induction R using Finset.induction_on with
    | empty =>
      intro ε hε
      apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).congr
      intro N
      have hnon : 0≤ε*(N:ℝ)^(3/2:ℝ) := by positivity
      simp [prob,bit,not_lt_of_ge hnon]
    | @insert c R hc ih =>
      intro ε hε
      let e := ε/2
      have he : 0<e := by unfold e; linarith
      have h₁ := ih e he
      have h₂ := off_short_fresh_actual_cell_absolute_tail L B base c.1.1 c.1.2 c.2 e he
      have hUpper := h₁.add h₂
      simp only [add_zero] at hUpper
      apply squeeze_zero' _ _ hUpper
      · exact Filter.Eventually.of_forall fun N=>by
          unfold prob
          apply Finset.sum_nonneg
          intro z hz
          apply mul_nonneg ((independentOffPrefixLaw N).weight_nonneg z hz)
          unfold bit
          split <;> norm_num
      · exact Filter.Eventually.of_forall fun N=>by
          refine (JSP960.BookJointSurvival.prob_mono_on (independentOffPrefixLaw N) _
            (fun z => decide (e*(N:ℝ)^(3/2:ℝ) < |∑ cell∈R,F cell N z|) ||
              decide (e*(N:ℝ)^(3/2:ℝ) < |F c N z|)) ?_).trans
                (finite_prob_or_bound (independentOffPrefixLaw N) _ _)
          intro z _ hz
          have hz' := of_decide_eq_true hz
          rw [Finset.sum_insert hc] at hz'
          by_cases h : e*(N:ℝ)^(3/2:ℝ) < |∑ cell∈R,F cell N z|
          · simp [h]
          · have h' : e*(N:ℝ)^(3/2:ℝ) < |F c N z| := by
              have habs := abs_add_le (F c N z) (∑ cell∈R,F cell N z)
              have heq : ε*(N:ℝ)^(3/2:ℝ) =
                  e*(N:ℝ)^(3/2:ℝ)+e*(N:ℝ)^(3/2:ℝ) := by unfold e; ring
              rw [heq] at hz'
              linarith only [habs,hz',le_of_not_gt h]
            simp only [decide_eq_true h',Bool.or_true]
  exact hTail Finset.univ ε hε

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
