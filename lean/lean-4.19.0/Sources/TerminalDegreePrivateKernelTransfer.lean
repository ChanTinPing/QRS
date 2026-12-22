module

public import TerminalDegreeTrialRoster
@[expose] public section

/-!
# Exact true-to-private conditional kernel for a fresh degree trial

The physical read roster is the one actually accumulated in earlier
trials. Choosing a new seed is independent of that ledger. The entire
censored record (not just its answer bit) matches a fresh private
occurrence program on the same guarded root and preceding ledger.
-/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable JSP960.BookSingleSurvival
noncomputable section
variable {E K O V T A : Type*} [Fintype E] [DecidableEq E] [DecidableEq K]
  [Fintype O] [DecidableEq O] [Fintype V] [DecidableEq V]

theorem degree_private_record_on_physical_fibre
    (P : E→FiniteLaw V) (physical : O→K) (key : O→E)
    (reject : List (O×V)→O→Bool) (test : List (O×V)×Option T→Bool)
    (p : Program O V T) (seen : Finset K) (h : List (O×V)) (U : Finset E) (x : E→V)
    (hOld : ∀ o,key o∈U→physical o∈seen)
    (hC : ∀ i j,key i=key j→physical i=physical j) :
    probability (piLaw P) (fun y=>degreeReadFibre U x y ∧
      test (degreeLogEval physical key reject y seen h p)=true)=
      probability (piLaw P) (degreeReadFibre U x)*
      probability (piLaw (P∘key)) (fun y=>test (degreeLogEval physical id reject y seen h p)=true) := by
  classical
  rw [degree_log_eval_fibre P physical key reject test p seen h U x hOld hC]
  have hI : ∀ i j : O,id i=id j→physical i=physical j := fun i j h=>congrArg physical h
  have hP : ∃ y : O→V,True := by
    exact ⟨x∘key,trivial⟩
  obtain ⟨y,_⟩:=hP
  have hp := degree_log_eval_fibre (P∘key) physical id reject test p seen h ∅ y
    (by simp) hI
  have hEmpty : degreeReadFibre ∅ y=(fun _=>True) := by
    funext z
    simp [degreeReadFibre]
  rw [hEmpty] at hp
  simp only [true_and,probability_const,ite_true,one_mul,Function.comp_id] at hp
  rw [hp]

variable [Fintype A]

/-- A one-step conditional probability identity for an independent
fresh seed, prior to running the genuine shared-priority checker. -/
theorem degree_fresh_seed_trial_on_fibre
    (P : E→FiniteLaw V) (S : FiniteLaw A) (physical : A→O→K) (key : A→O→E)
    (reject : A→List (O×V)→O→Bool)
    (test : A→List (O×V)×Option T→Bool) (p : A→Program O V T)
    (seen : A→Finset K) (h : A→List (O×V)) (U : Finset E) (x : E→V)
    (hOld : ∀ a o,key a o∈U→physical a o∈seen a)
    (hC : ∀ a i j,key a i=key a j→physical a i=physical a j) :
    probability (join S (fun _=>piLaw P)) (fun y=>degreeReadFibre U x y.2 ∧
      test y.1 (degreeLogEval (physical y.1) (key y.1) (reject y.1) y.2 (seen y.1) (h y.1) (p y.1))=true)=
      probability (piLaw P) (degreeReadFibre U x)*
      (∑ a,S.mass a*probability (piLaw (P∘key a))
        (fun y=>test a (degreeLogEval (physical a) id (reject a) y (seen a) (h a) (p a))=true)) := by
  rw [probability_join,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [degree_private_record_on_physical_fibre P (physical a) (key a) (reject a) (test a) (p a)
    (seen a) (h a) U x (hOld a) (hC a)]
  ring

#print axioms degree_private_record_on_physical_fibre
#print axioms degree_fresh_seed_trial_on_fibre
end
end JSP960.TerminalDegreeAdaptive
