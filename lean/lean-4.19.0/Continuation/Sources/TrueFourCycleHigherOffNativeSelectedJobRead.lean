module

public import TrueFourCycleHigherOffNativeLowFields
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- Convert the exact indexed physical job, not a copied clock law, to the
selected-plan readout on a shared or private slot. -/
theorem higher_off_physical_job_pair_eq {Root : Type*}
    {g : Graph} {os : List Offer} {B s : ℕ}
    (roots : Fin s→Call Root g os B) (x : OfferType os×Fin (s+1)→ℝ) (i : Fin s) :
    higherOffPhysicalJob roots x (higherOffSharedJob i) =
      ⟨higherOffSelectedGet Prod.snd x 0, roots i, 1⟩ ∧
    higherOffPhysicalJob roots x (higherOffPrivateJob i) =
      ⟨higherOffSelectedGet Prod.snd x i.succ, roots i, 1⟩ := by
  have h₀ : higherOffRootIndex s (higherOffSharedJob i)=i := by
    simp [higherOffRootIndex,higherOffSharedJob]
  have h₁ : higherOffRootIndex s (higherOffPrivateJob i)=i := by
    change Sum.elim id id
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i : Fin s ⊕ Fin s))) = i
    simp only [Equiv.symm_apply_apply,Sum.elim_inr,id]
  have hw₀ : higherOffReplicaIndex s (higherOffSharedJob i)=0 := by
    simp [higherOffReplicaIndex,higherOffSharedJob]
  have hw₁ : higherOffReplicaIndex s (higherOffPrivateJob i)=i.succ := by
    change Sum.elim (fun _ : Fin s => (0 : Fin (s+1))) Fin.succ
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i : Fin s ⊕ Fin s))) = i.succ
    simp only [Equiv.symm_apply_apply,Sum.elim_inr]
  constructor
  · simp only [higherOffPhysicalJob,h₀,hw₀]
    have h : (fun o : Address Root g os B => rawReplicaPriority os x (fun _=>0) o.2.val) =
      higherOffSelectedGet Prod.snd x 0 := by
      funext o
      exact rawReplicaPriority_on_type os x (fun _=>0) o.2
    rw [h]
  · simp only [higherOffPhysicalJob,h₁,hw₁]
    have h : (fun o : Address Root g os B => rawReplicaPriority os x (fun _=>i.succ) o.2.val) =
      higherOffSelectedGet Prod.snd x i.succ := by
      funext o
      exact rawReplicaPriority_on_type os x (fun _=>i.succ) o.2
    rw [h]

#print axioms higher_off_physical_job_pair_eq
end
end JSP960.TrueFourCycle
