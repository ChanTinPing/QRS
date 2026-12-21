module

public import TerminalDegreeCensoredLogKernel
@[expose] public section

/-!
# Exact repeated-trial physical cylinder

A later trial is selected by previous *observed* records, including
aborts and the seed labels already chosen. An equality of entire
histories fixes exactly the union of their read coordinates.
-/
namespace JSP960.TerminalDegreeAdaptive
open Finset
noncomputable section
variable {E V A B : Type*} [DecidableEq E]

def degreeTrials (run : List (A×B)→A→(E→V)→B) (x : E→V)
    (h : List (A×B)) : List A→List (A×B)
  | []=>[]
  | a::as=>let b := run h a x
    (a,b)::degreeTrials run x ((a,b)::h) as

def degreeReadTrialKeys (takeKeys : List (A×B)→A→B→Finset E)
    (h : List (A×B)) : List (A×B)→Finset E
  | []=>∅
  | (a,b)::xs=>takeKeys h a b ∪ degreeReadTrialKeys takeKeys ((a,b)::h) xs

theorem degree_trials_are_exact_cylinder
    (run : List (A×B)→A→(E→V)→B)
    (takeKeys : List (A×B)→A→B→Finset E)
    (x y : E→V)
    (hOne : ∀ h a,run h a y=run h a x ↔
      ∀ i∈takeKeys h a (run h a x),y i=x i)
    (h : List (A×B)) (seeds : List A) :
    degreeTrials run y h seeds=degreeTrials run x h seeds ↔
      ∀ i∈degreeReadTrialKeys takeKeys h (degreeTrials run x h seeds),y i=x i := by
  induction seeds generalizing h with
  | nil => simp [degreeTrials,degreeReadTrialKeys]
  | cons a rest ih =>
    simp only [degreeTrials,degreeReadTrialKeys,List.cons.injEq,Prod.mk.injEq,true_and]
    constructor
    · rintro ⟨hEq,hRest⟩ i hi
      rcases mem_union.mp hi with hi|hi
      · exact (hOne h a).mp hEq i hi
      · rw [hEq] at hRest
        exact (ih _).mp hRest i hi
    · intro hAll
      have hEq := (hOne h a).mpr (fun i hi=>hAll i (mem_union_left _ hi))
      refine ⟨hEq,?_⟩
      rw [hEq]
      exact (ih _).mpr (fun i hi=>hAll i (mem_union_right _ hi))

/-- For a real read-log record, the observable key roster includes
all real eagerly read values even if the output is an abort. -/
def degreeObservedRecordKeys {O T : Type*} (key : O→E)
    (z : List (O×V)×Option T) : Finset E :=
  (z.1.map (fun a=>key a.1)).toFinset

theorem degree_observed_record_key_fibre {O T K : Type*} [DecidableEq K]
    (physical : O→K) (key : O→E) (reject : List (O×V)→O→Bool)
    (x y : E→V) (p : JSP960.BookSingleSurvival.Program O V T)
    (seen : Finset K) (h : List (O×V)) :
    degreeLogEval physical key reject y seen h p=degreeLogEval physical key reject x seen h p ↔
      ∀ i∈degreeObservedRecordKeys key (degreeLogEval physical key reject x seen h p),y i=x i := by
  classical
  have hVal : ∀ a∈(degreeLogEval physical key reject x seen h p).1,a.2=x (key a.1) := by
    intro a ha
    exact ((degree_log_cylinder physical key reject x x p seen h).mp rfl a ha).symm
  rw [degree_log_cylinder]
  constructor
  · intro hh i hi
    obtain ⟨a,ha,hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    rw [←hEq,hh a ha,hVal a ha]
  · intro hh a ha
    exact (hh _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩))).trans (hVal a ha).symm

#print axioms degree_trials_are_exact_cylinder
#print axioms degree_observed_record_key_fibre
end
end JSP960.TerminalDegreeAdaptive
