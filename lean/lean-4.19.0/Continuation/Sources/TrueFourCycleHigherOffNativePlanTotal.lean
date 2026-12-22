module

public import TrueFourCycleHigherOffNativeRankFields
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.FirstRead MeasureTheory
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem higher_off_least_ignores_inactive {K : Type*} [DecidableEq K]
    (S : Finset (Fin 4)) (pool : Fin 4→Finset K) :
    higherOffLeastIsolated S (fun j => if j∈S then pool j else ∅) =
      higherOffLeastIsolated S pool := by
  have h : higherOffIsolated S (fun j => if j∈S then pool j else ∅) =
      higherOffIsolated S pool := by
    ext j
    by_cases hj : j∈S
    · simp only [higherOffIsolated,Finset.mem_filter,hj,ite_eq_left,true_and]
      constructor <;> intro hh i hi hne <;> simpa only [ite_eq_left hi] using hh i hi hne
    · simp [higherOffIsolated,hj]
  simp only [higherOffLeastIsolated,h]

theorem higher_off_table_plan_involutive {O C : Type*} {os : List Offer} {W : ℕ}
    (kind : O→Offer) (S : Finset (Fin 4)) (shared : Fin W) (priv : Fin 4→Fin W)
    (T : Fin 4×Bool→List (Action C O)) :
    Function.Involutive (higherOffReplicaPlanFromTable (os:=os) kind S shared priv T) := by
  unfold higherOffReplicaPlanFromTable
  dsimp only
  cases h : higherOffLeastIsolated S
      (fun i => higherOffReadTable kind T i false ∪ higherOffReadTable kind T i true) with
  | none =>
    simp only
    intro x
    rfl
  | some i =>
    simp only
    intro x
    change (x.1, (if x.1.val∈_ then Equiv.swap shared (priv i) else Equiv.refl _)
      ((if x.1.val∈_ then Equiv.swap shared (priv i) else Equiv.refl _) x.2))=x
    split <;> simp_all

theorem higher_off_literal_native_plan_fibers {Root : Type*}
    {g : Graph} {os : List Offer} {B s : ℕ} [Fintype Root]
    (hi : ∀ U∈os,Eligible g U)
    (S : Finset (Fin 4)) (label : Fin s ≃ S) (roots : Fin s→Call Root g os B)
    (dummy : Call Root g os B) (k : ℕ) :
    let P := actualPresentation Root g os B hi
    let tr (x : OfferType os×Fin (s+1)→ℝ) (j : Fin 4×Bool) :=
      (timed (higherOffSelectedGet Prod.snd x (if j.2 then higherOffActiveSlot label j.1 else 0))
        P.catalog P.next k (higherOffActiveRoot label roots dummy j.1) 1).1
    MeasurableFibers (fun x=>higherOffReplicaPlanFromTable (os:=os)
        (fun o : Address Root g os B=>o.2.val) S 0 (higherOffActiveSlot label) (tr x)) := by
  intro P tr
  exact higher_off_measurable_clock_plan_from_actual_tapes _ S 0 (higherOffActiveSlot label)
    (fun j x=>higherOffSelectedGet Prod.snd x (if j.2 then higherOffActiveSlot label j.1 else 0))
    (fun j o=>measurable_pi_apply (o.2,if j.2 then higherOffActiveSlot label j.1 else 0))
    P.catalog P.next k (higherOffActiveRoot label roots dummy)

end
end JSP960.TrueFourCycle
