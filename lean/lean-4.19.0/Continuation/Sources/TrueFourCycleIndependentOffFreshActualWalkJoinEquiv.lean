module

public import TrueFourCycleIndependentOffFreshWalkExactMasks
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators Matrix
noncomputable section

def offFreshTakeWalkCode {I : Type*} :
    (t s : ℕ) → OffFreshWalkCode I (s+t) → OffFreshWalkCode I t
  | 0,_,_=>PUnit.unit
  | t+1,s,q=>(q.1,offFreshTakeWalkCode t s q.2)

def offFreshDropWalkCode {I : Type*} :
    (t s : ℕ) → OffFreshWalkCode I (s+t) → OffFreshWalkCode I s
  | 0,_,q=>q
  | t+1,s,q=>offFreshDropWalkCode t s q.2

theorem off_fresh_take_join_walk {I : Type*} (s t : ℕ) :
    ∀ (p : OffFreshWalkCode I t) (q : OffFreshWalkCode I s),
      offFreshTakeWalkCode t s (offFreshJoinWalkCodes t s p q)=p := by
  induction t with
  | zero => intro p q; cases p; rfl
  | succ t ih =>
    intro p q
    change (p.1,offFreshTakeWalkCode t s (offFreshJoinWalkCodes t s p.2 q))=p
    simp only [ih,Prod.eta]

theorem off_fresh_drop_join_walk {I : Type*} (s t : ℕ) :
    ∀ (p : OffFreshWalkCode I t) (q : OffFreshWalkCode I s),
      offFreshDropWalkCode t s (offFreshJoinWalkCodes t s p q)=q := by
  induction t with
  | zero => intros; rfl
  | succ t ih => intro p q; exact ih p.2 q

theorem off_fresh_join_take_drop_walk {I : Type*} (s t : ℕ) :
    ∀ q : OffFreshWalkCode I (s+t),
      offFreshJoinWalkCodes t s (offFreshTakeWalkCode t s q) (offFreshDropWalkCode t s q)=q := by
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro q
    change (q.1,offFreshJoinWalkCodes t s (offFreshTakeWalkCode t s q.2)
      (offFreshDropWalkCode t s q.2))=q
    simp only [ih,Prod.eta]

/-- The finite product of partial tapes reindexes the precise
original endpoint tape. Thus the subsequent mask identities
count each physical label word exactly once. -/
def offFreshActualWalkJoinEquiv (I : Type*) (t s : ℕ) :
    OffFreshWalkCode I t×OffFreshWalkCode I s≃OffFreshWalkCode I (s+t) where
  toFun q := offFreshJoinWalkCodes t s q.1 q.2
  invFun q := (offFreshTakeWalkCode t s q,offFreshDropWalkCode t s q)
  left_inv q := Prod.ext (off_fresh_take_join_walk s t q.1 q.2) (off_fresh_drop_join_walk s t q.1 q.2)
  right_inv := off_fresh_join_take_drop_walk s t

#print axioms offFreshActualWalkJoinEquiv
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
