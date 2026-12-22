module

public import TerminalDegreePrivateScoutGrid
public import TerminalDegreeCensoredReadBudget
public import TerminalDegreePackedTrial
@[expose] public section

/-! Make both the trial index and the tiny finite-grid embedding
explicit in a genuine read program. Physical triangle keys do not
carry the trial index, but synthetic entry keys do. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookSingleSurvival Catalog Visits
noncomputable section
variable {I O V W E K B : Type*} [DecidableEq K]

def degreeAdaptProgram (j : I) (f : V→W) :
    Program O W B→Program (I×O) V B
  | .stop b=>.stop b
  | .ask o q=>.ask (j,o) (fun x=>degreeAdaptProgram j f (q (f x)))

def degreeStripTaggedRecord (f : V→W) (z : DegreeRecord (I×O) V B) : DegreeRecord O W B :=
  (z.1.map (fun a=>(a.1.2,f a.2)),z.2)

theorem degree_adapted_logged_record
    (j : I) (f : V→W)
    (physical : I×O→K) (key : I×O→E) (x : E→V)
    (r : List ((I×O)×V)→(I×O)→Bool) (r' : List (O×W)→O→Bool)
    (hR : ∀ h o,r h (j,o)=r' (h.map (fun a=>(a.1.2,f a.2))) o)
    (S : Finset K) (h : List ((I×O)×V)) (p : Program O W B) :
    degreeStripTaggedRecord f (degreeLogEval physical key r x S h (degreeAdaptProgram j f p))=
      degreeLogEval (fun o=>physical (j,o)) id r'
        (fun o=>f (x (key (j,o)))) S (h.map (fun a=>(a.1.2,f a.2))) p := by
  induction p generalizing S h with
  | stop b => rfl
  | ask o q ih =>
    by_cases hb : physical (j,o)∈S ∨ r h (j,o)=true
    · simp [degreeAdaptProgram,degreeLogEval,degreeStripTaggedRecord,hR] at hb ⊢
      simp [hb]
    · have hg := ih (f (x (key (j,o)))) (insert (physical (j,o)) S) (((j,o),x (key (j,o)))::h)
      have hh : ¬(physical (j,o)∈S ∨ r' (List.map (fun a=> (a.1.2,f a.2)) h) o=true) := by
        rwa [←hR]
      simp only [degreeAdaptProgram,degreeLogEval,ite_eq_right hb,ite_eq_right hh,degreeStripTaggedRecord,List.map_cons,id_eq]
        at hg ⊢
      have hA := congrArg Prod.fst hg
      have hB := congrArg Prod.snd hg
      exact Prod.ext (congrArg (List.cons (o,f (x (key (j,o))))) hA) hB

theorem degree_adapted_read_tag
    (j : I) (f : V→W)
    (physical : I×O→K) (key : I×O→E) (x : E→V)
    (r : List ((I×O)×V)→(I×O)→Bool) (S : Finset K) (h : List ((I×O)×V)) (p : Program O W B) :
    ∀ z∈(degreeLogEval physical key r x S h (degreeAdaptProgram j f p)).1,z.1.1=j := by
  induction p generalizing S h with
  | stop b => simp [degreeAdaptProgram,degreeLogEval]
  | ask o q ih =>
    by_cases hb : physical (j,o)∈S ∨ r h (j,o)=true
    · simp [degreeAdaptProgram,degreeLogEval,hb]
    · simp only [degreeAdaptProgram,degreeLogEval,ite_eq_right hb,List.mem_cons]
      intro z hz
      exact hz.elim (fun hz=>hz.symm ▸ rfl) (ih _ _ _ z)

def degreeTaggedCap (J : ℕ) (h : List ((I×Event O)×V)) (o : I×Event O) : Bool :=
  degreePhysicalCapReject J (h.map (fun a=>(a.1.2,a.2))) o.2

theorem degree_tagged_cap_natural (J : ℕ) (f : V→W) (j : I)
    (h : List ((I×Event O)×V)) (o : Event O) :
    degreeTaggedCap J h (j,o)=
      degreePhysicalCapReject J (h.map (fun a=>(a.1.2,f a.2))) o := by
  exact degree_cap_reject_ignores_values J _ _ (by simp [List.map_map,Function.comp_def]) _

#print axioms degree_adapted_logged_record
end
end JSP960.TerminalDegreeAdaptive
