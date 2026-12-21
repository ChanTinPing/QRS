module

public import TerminalDegreePrivateKernelTransfer
@[expose] public section

/-! Exact step likelihood on a physically realized transcript. The
latent common clock vector is never resampled: fixing a history exposes
its exact read cylinder, and only the next censored record is replayed
privately. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable JSP960.BookSingleSurvival
noncomputable section
variable {E V A B : Type*}

def degreeFitsHistory (run : List (A×B)→A→(E→V)→B) (h : List (A×B))
    (obs : List (A×B)) (x : E→V) : Prop :=
  degreeTrials run x h (obs.map Prod.fst)=obs

theorem degree_trials_append (run : List (A×B)→A→(E→V)→B) (x : E→V)
    (h : List (A×B)) (a b : List A) :
    let obs := degreeTrials run x h a
    degreeTrials run x h (a++b)=obs++degreeTrials run x (obs.reverse++h) b := by
  induction a generalizing h with
  | nil => simp [degreeTrials]
  | cons a as ih =>
    simp only [degreeTrials,List.cons_append,List.reverse_cons,List.append_assoc]
    exact congrArg (List.cons (a,run h a x)) (ih ((a,run h a x)::h))

theorem degree_trials_length (run : List (A×B)→A→(E→V)→B) (x : E→V)
    (h : List (A×B)) (a : List A) : (degreeTrials run x h a).length=a.length := by
  induction a generalizing h with
  | nil => rfl
  | cons a as ih => simp [degreeTrials,ih]

theorem degree_fits_history_append (run : List (A×B)→A→(E→V)→B)
    (h obs : List (A×B)) (a : A) (b : B) (x : E→V) :
    degreeFitsHistory run h (obs++[(a,b)]) x ↔
      degreeFitsHistory run h obs x ∧ run (obs.reverse++h) a x=b := by
  unfold degreeFitsHistory
  rw [List.map_append,List.map_singleton,degree_trials_append]
  let o := degreeTrials run x h (obs.map Prod.fst)
  let s := run (o.reverse++h) a x
  change o++[(a,s)]=obs++[(a,b)] ↔ o=obs ∧ run (obs.reverse++h) a x=b
  have hL : o.length=obs.length := by simp [o,degree_trials_length]
  constructor
  · intro he
    have h1 : o=obs := by
      have hT := congrArg (List.take obs.length) he
      rw [←hL,List.take_left,hL,List.take_left] at hT
      exact hT
    refine ⟨h1,?_⟩
    dsimp only [s] at he
    rw [h1] at he
    have hh := congrArg (List.drop obs.length) he
    simpa only [List.drop_left,List.cons.injEq,Prod.mk.injEq,true_and,and_true] using hh
  · intro hx
    dsimp only [s]
    rw [hx.1,hx.2]

variable {O K T : Type*} [DecidableEq K]
variable [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
abbrev DegreeRecord (O V T : Type*) := List (O×V)×Option T

/-- For every possible fixed observed prefix, even a zero-mass prefix,
the next record likelihood has its true physical-history probability
as a factor, times the law of an independent occurrence tape. -/
theorem degree_shared_record_atom {A : Type*}
    (P : E→FiniteLaw V)
    (physical : A→O→K) (key : A→O→E)
    (r : List (A×DegreeRecord O V T)→A→List (O×V)→O→Bool)
    (p : List (A×DegreeRecord O V T)→A→Program O V T)
    (old : List (A×DegreeRecord O V T)→A→Finset K)
    (h obs : List (A×DegreeRecord O V T)) (a : A) (b : DegreeRecord O V T)
    (hCompat : ∀ a i j,key a i=key a j→physical a i=physical a j)
    (hOld : ∀ o,key a o∈degreeReadTrialKeys (fun _ u v=>degreeObservedRecordKeys (key u) v) h obs →
      physical a o∈old (obs.reverse++h) a) :
    let run := fun h a x=>degreeLogEval (physical a) (key a) (r h a) x (old h a) [] (p h a)
    let ha := obs.reverse++h
    probability (piLaw P) (degreeFitsHistory run h (obs++[(a,b)]))=
    probability (piLaw P) (degreeFitsHistory run h obs) *
      probability (piLaw (P∘key a))
        (fun x=>degreeLogEval (physical a) id (r ha a) x (old ha a) [] (p ha a)=b) := by
  classical
  dsimp only
  let run := fun h a x=>degreeLogEval (physical a) (key a) (r h a) x (old h a) [] (p h a)
  let A₀ := degreeFitsHistory run h obs
  let S := degreeReadTrialKeys (fun _ u v=>degreeObservedRecordKeys (key u) v) h obs
  have hA : degreeFitsHistory run h (obs++[(a,b)]) =
      fun y=>A₀ y ∧ run (obs.reverse++h) a y=b := by
    funext y
    exact propext (degree_fits_history_append run h obs a b y)
  change probability (piLaw P) (degreeFitsHistory run h (obs++[(a,b)])) =
    probability (piLaw P) A₀ * _
  rw [hA]
  by_cases hExists : ∃ x,A₀ x
  · obtain ⟨x,hX⟩:=hExists
    have hFits : A₀=degreeReadFibre S x := by
      funext y
      apply propext
      have h1 (k u) : run k u y=run k u x ↔
          ∀ i∈degreeObservedRecordKeys (key u) (run k u x),y i=x i :=
        degree_observed_record_key_fibre (physical u) (key u) (r k u) x y (p k u) (old k u) []
      have hh := degree_trials_are_exact_cylinder run
        (fun _ u v=>degreeObservedRecordKeys (key u) v) x y h1 h (obs.map Prod.fst)
      change degreeTrials run x h (obs.map Prod.fst)=obs at hX
      rw [hX] at hh
      exact hh
    rw [hFits]
    let k := obs.reverse++h
    have hC := degree_private_record_on_physical_fibre P (physical a) (key a) (r k a)
      (fun z=>decide (z=b)) (p k a) (old k a) [] S x hOld (hCompat a)
    simp only [decide_eq_true_eq] at hC
    exact hC
  · have hFalse (y : E→V) : ¬A₀ y := fun hy=>hExists ⟨y,hy⟩
    have heq : A₀=(fun _=>False) := funext (fun y=>propext ⟨hFalse y,False.elim⟩)
    simp [heq,probability_const]

#print axioms degree_shared_record_atom
end
end JSP960.TerminalDegreeAdaptive
