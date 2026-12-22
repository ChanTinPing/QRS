module

public import TrueFourCycleHigherOffNativeSelectedJobRead
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- The four-rim selector uses dummy rows only outside the active subtype.
The native list retains exactly its 2s original jobs. -/
def higherOffActiveSlot {s : ℕ} {S : Finset (Fin 4)}
    (label : Fin s ≃ S) (i : Fin 4) : Fin (s+1) :=
  if h : i∈S then (label.symm ⟨i,h⟩).succ else 0

def higherOffActiveRoot {s : ℕ} {S : Finset (Fin 4)} {C : Type*}
    (label : Fin s ≃ S) (root : Fin s→C) (dummy : C) (i : Fin 4) : C :=
  if h : i∈S then root (label.symm ⟨i,h⟩) else dummy

@[simp] theorem higher_off_active_slot_label {s : ℕ} {S : Finset (Fin 4)}
    (label : Fin s ≃ S) (i : Fin s) :
    higherOffActiveSlot label (label i).val = i.succ := by
  simp [higherOffActiveSlot,(label i).property]

@[simp] theorem higher_off_active_root_label {s : ℕ} {S : Finset (Fin 4)} {C : Type*}
    (label : Fin s ≃ S) (root : Fin s→C) (dummy : C) (i : Fin s) :
    higherOffActiveRoot label root dummy (label i).val = root i := by
  simp [higherOffActiveRoot,(label i).property]

theorem higher_off_selected_actual_fin_replay {Root : Type*}
    {g : Graph} {os : List Offer} {B s : ℕ} (hi : ∀ U∈os,Eligible g U)
    (S : Finset (Fin 4)) (label : Fin s ≃ S) (roots : Fin s → Call Root g os B)
    (dummy : Call Root g os B) (k : ℕ) (x : OfferType os×Fin (s+1)→ℝ)
    (i : Fin s) :
    let P := actualPresentation Root g os B hi
    let run (z : OfferType os×Fin (s+1)→ℝ) (j : Fin 4) (b : Bool) :=
      timed (higherOffSelectedGet Prod.snd z (if b then higherOffActiveSlot label j else 0))
        P.catalog P.next k (higherOffActiveRoot label roots dummy j) 1
    let tr := fun j : Fin 4×Bool => (run x j.1 j.2).1
    let pool := fun j=>higherOffReadTable (fun o : Address Root g os B=>o.2.val) tr j false ∪
        higherOffReadTable (fun o : Address Root g os B=>o.2.val) tr j true
    higherOffLeastIsolated S pool=some (label i).val →
    let y := x ∘ higherOffReplicaPlanFromTable (os:=os)
      (fun o : Address Root g os B=>o.2.val) S 0 (higherOffActiveSlot label) tr
    let native (z : OfferType os×Fin (s+1)→ℝ) (j : Fin (s+s)) :=
      let J := higherOffPhysicalJob roots z j
      timed J.get P.catalog P.next k J.root J.cutoff
    (native y (higherOffSharedJob i)=native x (higherOffPrivateJob i)) ∧
    (native y (higherOffPrivateJob i)=native x (higherOffSharedJob i)) ∧
    (∀ j : Fin s,j≠i →
      native y (higherOffSharedJob j)=native x (higherOffSharedJob j) ∧
      native y (higherOffPrivateJob j)=native x (higherOffPrivateJob j)) := by
  intro P run tr pool hPick y native
  obtain ⟨_,hTwo,hRest⟩ := higher_off_replay_actual_least_plan
    (Prod.snd : Address Root g os B→OfferType os) x S 0 (higherOffActiveSlot label)
    P.catalog P.next k (higherOffActiveRoot label roots dummy) 1 (label i).val hPick
  have hShared (z : OfferType os×Fin (s+1)→ℝ) (j : Fin s) :
      native z (higherOffSharedJob j)=run z (label j).val false := by
    simp [native,run,(higher_off_physical_job_pair_eq roots z j).1]
  have hPrivate (z : OfferType os×Fin (s+1)→ℝ) (j : Fin s) :
      native z (higherOffPrivateJob j)=run z (label j).val true := by
    simp [native,run,(higher_off_physical_job_pair_eq roots z j).2]
  refine ⟨?_,?_,?_⟩
  · simpa only [hShared,hPrivate] using! hTwo.1
  · simpa only [hPrivate,hShared] using! hTwo.2
  · intro j hj
    have hne : (label j).val ≠ (label i).val := by
      intro h
      exact hj (label.injective (Subtype.ext h))
    exact ⟨by simpa only [hShared] using hRest _ (label j).property hne false,
      by simpa only [hPrivate] using! hRest _ (label j).property hne true⟩

#print axioms higher_off_selected_actual_fin_replay
end
end JSP960.TrueFourCycle
