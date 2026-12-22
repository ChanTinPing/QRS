module

public import TerminalDegreeCensoredProgram
@[expose] public section

/-! All the actual clock answers in a censored adaptive trial, including
an aborted trial, form a true conditioning cylinder for the next round.
The next-round private simulator has the same law for the entire record. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable JSP960.BookSingleSurvival
noncomputable section
variable {K O V A E : Type*} [DecidableEq K]

def degreeLogEval (physical : O→K) (key : O→E)
    (reject : List (O×V)→O→Bool) (get : E→V)
    (seen : Finset K) (h : List (O×V)) : Program O V A→List (O×V)×Option A
  | .stop a=>([],some a)
  | .ask o f =>
    if physical o∈seen ∨ reject h o=true then ([],none)
    else
      let result := degreeLogEval physical key reject get (insert (physical o) seen)
        ((o,get (key o))::h) (f (get (key o)))
      ((o,get (key o))::result.1,result.2)

theorem degree_log_cylinder
    (physical : O→K) (key : O→E) (reject : List (O×V)→O→Bool)
    (x y : E→V) (p : Program O V A) (seen : Finset K) (h : List (O×V)) :
    degreeLogEval physical key reject y seen h p=degreeLogEval physical key reject x seen h p ↔
      ∀ a∈(degreeLogEval physical key reject x seen h p).1,y (key a.1)=a.2 := by
  classical
  induction p generalizing seen h with
  | stop a => simp [degreeLogEval]
  | ask o k ih =>
    by_cases hd : physical o∈seen ∨ reject h o=true
    · simp [degreeLogEval,hd]
    · simp only [degreeLogEval,ite_eq_right hd,List.mem_cons]
      constructor
      · intro he
        have hhead : y (key o)=x (key o) :=
          (Prod.mk.inj (List.cons.inj (congrArg Prod.fst he)).1).2
        have ht : degreeLogEval physical key reject y (insert (physical o) seen)
            ((o,x (key o))::h) (k (x (key o)))=
          degreeLogEval physical key reject x (insert (physical o) seen)
            ((o,x (key o))::h) (k (x (key o))) := by
          conv at he => lhs; rw [hhead]
          have hh := Prod.mk.inj he
          exact Prod.ext (List.cons.inj hh.1).2 hh.2
        intro a ha
        rcases ha with rfl|ha
        · exact hhead
        · exact (ih (x (key o)) _ _).mp ht a ha
      · intro he
        have hhead := he (o,x (key o)) (Or.inl rfl)
        change y (key o)=x (key o) at hhead
        rw [hhead,(ih (x (key o)) _ _).mpr (fun a ha=>he a (Or.inr ha))]

theorem degree_log_result_eq_censored
    (physical : O→K) (key : O→E) (reject : List (O×V)→O→Bool)
    (get : E→V) (p : Program O V A) (seen : Finset K) (h : List (O×V)) :
    (degreeLogEval physical key reject get seen h p).2=
      degreeCensoredEval physical key reject get seen h p := by
  induction p generalizing seen h with
  | stop a => rfl
  | ask o f ih =>
    by_cases hd : physical o∈seen ∨ reject h o=true
    · simp [degreeLogEval,degreeCensoredEval,hd]
    · simpa [degreeLogEval,degreeCensoredEval,hd] using ih (get (key o)) _ _

variable [Fintype V]

def degreeLogWeight (physical : O→K) (reject : List (O×V)→O→Bool)
    (Q : O→FiniteLaw V) (test : List (O×V)×Option A→Bool)
    (seen : Finset K) (h : List (O×V)) : Program O V A→ℝ
  | .stop a=>if test ([],some a) then 1 else 0
  | .ask o f=>if physical o∈seen ∨ reject h o=true then (if test ([],none) then 1 else 0)
    else ∑ b, (Q o).mass b*
      degreeLogWeight physical reject Q (fun z=>test ((o,b)::z.1,z.2))
        (insert (physical o) seen) ((o,b)::h) (f b)

variable [Fintype E] [DecidableEq E] [DecidableEq V]

theorem degree_log_eval_fibre
    (P : E→FiniteLaw V) (physical : O→K) (key : O→E) (reject : List (O×V)→O→Bool)
    (test : List (O×V)×Option A→Bool) (p : Program O V A)
    (seen : Finset K) (h : List (O×V)) (U : Finset E) (x : E→V)
    (hOld : ∀ o,key o∈U→physical o∈seen)
    (hCompat : ∀ i j,key i=key j→physical i=physical j) :
    probability (piLaw P) (fun y=>degreeReadFibre U x y ∧
      test (degreeLogEval physical key reject y seen h p)=true)=
      probability (piLaw P) (degreeReadFibre U x)*
        degreeLogWeight physical reject (P∘key) test seen h p := by
  classical
  induction p generalizing test seen h U x with
  | stop a =>
    cases hb : test ([],some a) <;> simp [degreeLogEval,degreeLogWeight,hb,probability_const]
  | ask o f ih =>
    by_cases hd : physical o∈seen ∨ reject h o=true
    · cases hb : test ([],none) <;> simp [degreeLogEval,degreeLogWeight,hd,hb,probability_const]
    · have hNot : key o∉U:=fun hh=>hd (Or.inl (hOld o hh))
      simp only [degreeLogEval,degreeLogWeight,ite_eq_right hd,Function.comp_apply]
      let K₀ := fun (b : V) (y : E→V) => degreeReadFibre U x y ∧
        let res := degreeLogEval physical key reject y (insert (physical o) seen) ((o,b)::h) (f b)
        test ((o,b)::res.1,res.2)=true
      change probability (piLaw P) (fun y=>K₀ (y (key o)) y)=_
      rw [degree_probability_split_key _ (fun y=>y (key o)) K₀,mul_sum]
      apply sum_congr rfl
      intro b _
      let τ := fun z : List (O×V)×Option A=>test ((o,b)::z.1,z.2)
      let E₀ := fun y=>τ (degreeLogEval physical key reject y (insert (physical o) seen)
        ((o,b)::h) (f b))=true
      have hEq (y : E→V) :
          (y (key o)=b ∧ K₀ b y) ↔
          (degreeReadFibre (insert (key o) U) (Function.update x (key o) b) y ∧ E₀ y) := by
        change (y (key o)=b ∧ degreeReadFibre U x y ∧ E₀ y)↔_
        rw [←degree_read_fibre_insert U x y (key o) b hNot]
        tauto
      simp_rw [hEq]
      have hNew (j : O) (hj : key j∈insert (key o) U) : physical j∈insert (physical o) seen := by
        rcases mem_insert.mp hj with hJ|hJ
        · exact mem_insert.mpr (Or.inl (hCompat j o hJ))
        · exact mem_insert.mpr (Or.inr (hOld j hJ))
      change probability (piLaw P) (fun x₁=>degreeReadFibre (insert (key o) U)
        (Function.update x (key o) b) x₁ ∧ τ (degreeLogEval physical key reject x₁
          (insert (physical o) seen) ((o,b)::h) (f b))=true)=_
      rw [ih b _ _ _ _ _ hNew]
      unfold degreeReadFibre
      rw [finite_priority_cylinder_mass,finite_priority_cylinder_mass,prod_insert hNot,Function.update_self]
      have hB : (∏ j∈U,(P j).mass (Function.update x (key o) b j))=∏ j∈U,(P j).mass (x j) := by
        apply prod_congr rfl
        intro j hj
        have hn : j≠key o := fun he=>hNot (he ▸ hj)
        rw [Function.update_of_ne hn]
      rw [hB]
      ring

#print axioms degree_log_cylinder
#print axioms degree_log_eval_fibre
end
end JSP960.TerminalDegreeAdaptive
