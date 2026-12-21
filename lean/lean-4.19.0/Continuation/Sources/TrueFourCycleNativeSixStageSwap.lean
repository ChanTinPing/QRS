module

public import TrueFourCycleNativeLateGenuineActualPaths
public import TrueFourCycleNativeCoreStageOrder
@[expose] public section

/-! Literal six raw sweeps, with all physical offer indices and the tape
unchanged, can be regrouped by swapping their secondary roots. The
proof only compares action sets, not parental order. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
noncomputable section
variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

theorem action_mem_mixed_trace_iff (P : Presentation O C g os) (q : ℕ)
    (Js : List (MixedJob O C V)) (a : Action C O) :
    a∈mixedTrace P q Js ↔ ∃ J∈Js,a∈mixedJobTrace P q J := by
  constructor
  · induction Js with
    | nil => simp [mixedTrace]
    | cons J Js ih =>
      rw [mixedTrace,List.mem_append]
      intro h
      rcases h with h|h
      · exact ⟨J,List.mem_cons_self,h⟩
      · obtain ⟨Z,hZ,h⟩ := ih h
        exact ⟨Z,List.mem_cons_of_mem _ hZ,h⟩
  · rintro ⟨J,hJ,hA⟩
    exact (mixed_job_trace_sublist P q Js J hJ).subset hA

def swapSecondaryRoot : Equiv.Perm (Fin 3) := Equiv.swap 1 2

def swapSecondaryStage (j : Fin 6) : Fin 6 :=
  if j=2 then 4 else if j=3 then 5 else if j=4 then 2 else if j=5 then 3 else j

private theorem swap_secondary_stage_inv (j : Fin 6) :
    swapSecondaryStage (swapSecondaryStage j)=j := by
  fin_cases j <;> decide

private theorem swap_secondary_stage_root (j : Fin 6) :
    sixSelectorRoot (swapSecondaryStage j)=swapSecondaryRoot (sixSelectorRoot j) := by
  fin_cases j <;> decide

private theorem swap_secondary_stage_mode (j : Fin 6) :
    sixSelectorMode (swapSecondaryStage j)=sixSelectorMode j := by
  fin_cases j <;> rfl

variable {Root : Type*} {B m : ℕ}

theorem raw_six_job_secondary_swap (phys : OfferType os≃Fin m) (T : OfferType os)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ)
    (j : Fin 6) :
    trueRawSixJob phys T (r∘swapSecondaryRoot) (t∘swapSecondaryRoot) x j =
      trueRawSixJob phys T r t x (swapSecondaryStage j) := by
  unfold trueRawSixJob
  rw [swap_secondary_stage_root,swap_secondary_stage_mode]
  rfl

theorem raw_six_job_secondary_swap_same_actions
    (P : Presentation (Address Root g os B) (Call Root g os B) g os)
    (phys : OfferType os≃Fin m) (T : OfferType os)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ)
    (q : ℕ) (a : Action (Call Root g os B) (Address Root g os B)) :
    a∈mixedTrace P q (List.ofFn (trueRawSixJob phys T (r∘swapSecondaryRoot) (t∘swapSecondaryRoot) x)) ↔
      a∈mixedTrace P q (List.ofFn (trueRawSixJob phys T r t x)) := by
  rw [action_mem_mixed_trace_iff,action_mem_mixed_trace_iff]
  constructor
  · rintro ⟨J,hJ,hA⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hJ
    rw [raw_six_job_secondary_swap] at hA
    exact ⟨_,List.mem_ofFn.mpr ⟨swapSecondaryStage j,rfl⟩,hA⟩
  · rintro ⟨J,hJ,hA⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hJ
    refine ⟨_,List.mem_ofFn.mpr ⟨swapSecondaryStage j,rfl⟩,?_⟩
    rwa [raw_six_job_secondary_swap,swap_secondary_stage_inv]

end
end JSP960.TrueFourCycle
