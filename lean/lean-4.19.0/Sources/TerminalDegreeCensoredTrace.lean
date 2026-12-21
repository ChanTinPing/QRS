module

public import TerminalDegreeCensoredProgram
@[expose] public section

/-! Exact pathwise meaning of a censored priority program. The checker
fails at the first disallowed event of its **uncensored** full tape.
When it does not fail it returns the true (not emulated) answer. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.BookSingleSurvival
noncomputable section
variable {K O V E A : Type*} [DecidableEq K]

def degreeAllowedTrace (physical : O→K) (key : O→E)
    (reject : List (O×V)→O→Bool) (get : E→V)
    (seen : Finset K) (h : List (O×V)) : List O→Prop
  | []=>True
  | o::os=> (physical o∉seen ∧ reject h o=false) ∧
    degreeAllowedTrace physical key reject get (insert (physical o) seen) ((o,get (key o))::h) os

theorem degree_censored_eval_full_trace
    (physical : O→K) (key : O→E) (reject : List (O×V)→O→Bool) (get : E→V)
    (seen : Finset K) (h : List (O×V)) (p : Program O V A) :
    degreeCensoredEval physical key reject get seen h p =
      @ite (Option A) (degreeAllowedTrace physical key reject get seen h (p.run (get∘key)).1)
        (Classical.propDecidable _) (some (p.run (get∘key)).2) none := by
  classical
  induction p generalizing seen h with
  | stop a => simp [degreeCensoredEval,Program.run,degreeAllowedTrace]
  | ask o k ih =>
    by_cases hd : physical o∈seen ∨ reject h o=true
    · have hb : ¬(physical o∉seen ∧ reject h o=false) := by
        rcases hd with hh|hh
        · exact fun ha=>ha.1 hh
        · exact fun ha=>Bool.noConfusion (hh.symm.trans ha.2)
      simp [degreeCensoredEval,degreeAllowedTrace,Program.run,hd,hb]
    · have ha : physical o∉seen := fun he=>hd (Or.inl he)
      have hb : reject h o=false := by
        cases hr : reject h o with
        | false => rfl
        | true => exact (hd (Or.inr hr)).elim
      simpa [degreeCensoredEval,degreeAllowedTrace,Program.run,ha,hb] using
        ih (get (key o)) (insert (physical o) seen) ((o,get (key o))::h)


/-- For an uncensored path the data of aborts depend only on the actual
word and prior recorded answers, never on a clock after the stop. -/
theorem degree_allowed_trace_of_audit
    (physical : O→K) (key : O→E) (reject : List (O×V)→O→Bool) (get : E→V)
    (seen : Finset K) (h : List (O×V)) (xs : List O)
    (hd : (xs.map physical).Nodup)
    (hOld : ∀ o∈xs,physical o∉seen)
    (hOk : ∀ as o bs, xs=as++o::bs →
      reject ((as.map (fun z=>(z,get (key z)))).reverse++h) o=false) :
    degreeAllowedTrace physical key reject get seen h xs := by
  classical
  induction xs generalizing seen h with
  | nil => trivial
  | cons o xs ih =>
    change (physical o∉seen ∧ reject h o=false) ∧ _ 
    refine ⟨⟨hOld o List.mem_cons_self,?_⟩,?_⟩
    · simpa using hOk [] o xs rfl
    · have hd' := List.nodup_cons.mp hd
      apply ih _ _ hd'.2
      · intro z hz hzOld
        rcases mem_insert.mp hzOld with hEq|hh
        · exact hd'.1 (List.mem_map.mpr ⟨z,hz,hEq⟩)
        · exact hOld z (List.mem_cons_of_mem _ hz) hh
      · intro as z bs hEq
        have hh := hOk (o::as) z bs (by simp [hEq])
        simpa [List.reverse_cons,List.append_assoc] using hh

#print axioms degree_censored_eval_full_trace
#print axioms degree_allowed_trace_of_audit
end
end JSP960.TerminalDegreeAdaptive
