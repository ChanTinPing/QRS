module

public import TrueFourCycleNativeLateOrdinaryChamber
@[expose] public section

/-! Transport one fixed bank between its decoded disjoint-sum
indices and any chronological order chamber. The operation does
not reselect a caller, pin, seed, or replica. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B B' : ℕ}

theorem ordered_mixed_slot_values_are_the_original_clock_order
    {A F T : Type*} {m : ℕ} (ord : A⊕F≃Fin m)
    (oldPin : A→T) (newPin : F→T) (x : T→ℝ) :
    let old := oldSlotsOfOrder ord
    let eA := (oldPaymentEquiv ord).symm
    let eF := (freshPaymentEquiv ord).symm
    let S := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m=>ℝ) (fun j=>j∈old)
    S.symm (x∘(oldPin∘eA),x∘(newPin∘eF))=(x∘Sum.elim oldPin newPin)∘ord.symm := by
  classical
  intro old eA eF S
  funext j
  by_cases hj : j∈old
  · change (if hj : j∈old then x (oldPin (eA ⟨j,hj⟩)) else x (newPin (eF ⟨j,hj⟩)))=_
    rw [dite_eq_left hj]
    obtain ⟨i,hi⟩ := (mem_old_slots_iff ord j).mp hj
    have he : eA ⟨j,hj⟩=i := by
      apply (oldPaymentEquiv ord).injective
      exact ((oldPaymentEquiv ord).apply_symm_apply ⟨j,hj⟩).trans (Subtype.ext hi.symm)
    change x (oldPin (eA ⟨j,hj⟩))=x (Sum.elim oldPin newPin (ord.symm j))
    rw [he,(congrArg ord.symm hi).symm.trans (ord.symm_apply_apply (.inl i))]
    rfl
  · change (if hj : j∈old then x (oldPin (eA ⟨j,hj⟩)) else x (newPin (eF ⟨j,hj⟩)))=_
    rw [dite_eq_right hj]
    obtain ⟨i,hi⟩ := (mem_fresh_slots_iff ord j).mp hj
    have he : eF ⟨j,hj⟩=i := by
      apply (freshPaymentEquiv ord).injective
      exact ((freshPaymentEquiv ord).apply_symm_apply ⟨j,hj⟩).trans (Subtype.ext hi.symm)
    change x (newPin (eF ⟨j,hj⟩))=x (Sum.elim oldPin newPin (ord.symm j))
    rw [he,(congrArg ord.symm hi).symm.trans (ord.symm_apply_apply (.inr i))]
    rfl

theorem actual_fixed_old_check_reindexes_exactly
    {A C : Type*} [Fintype A] [Fintype C]
    (e : C≃A)
    (hinit : ∀ T∈os,Eligible g T)
    (seen : Finset ℕ) (core : Finset Edge) (roots : Set (Call Root g os B))
    (oldBan : Finset Offer) (d : A→Call Unit g (trimOffers os oldBan) B') (k : A→ℕ)
    (Q : Type*) [DecidableEq Q]
    (addr : A→Address Root g os B→Q) (pin : A→Q) :
    let Ans := CatalogTape Root g os B×(Unit⊕Action (Call Root g os B) (Address Root g os B))
    oldAssayExistCheck catalog nextCall (fun j=>k (e j)+1) (addr∘e) (pin∘e)
      (fun (z : Ans)=>decodedOldCallerLegal hinit seen core roots oldBan (d∘e) (k∘e) z.1)
      (fun (z : Ans) _=>z.1) =
    oldAssayExistCheck catalog nextCall (fun j=>k j+1) addr pin
      (fun (z : Ans)=>decodedOldCallerLegal hinit seen core roots oldBan d k z.1)
      (fun (z : Ans) _=>z.1) := by
  classical
  intro Ans
  funext R z
  simp only [oldAssayExistCheck]
  congr 1
  apply propext
  constructor
  · rintro ⟨f,hF,hT⟩
    let f' := f∘e.symm
    refine ⟨f',?_,?_⟩
    · rcases hF with ⟨h1,h2,h3,h4,h5⟩
      refine ⟨h1,h2,h3,fun i j hij=>h4 _ _ (fun he=>hij (e.symm.injective he)),?_⟩
      intro j
      simpa [f'] using h5 (e.symm j)
    · simp only [pairedOldChecks,decide_eq_true_eq] at hT ⊢
      intro j
      simpa [f'] using hT (e.symm j)
  · rintro ⟨f,hF,hT⟩
    refine ⟨f∘e,?_,?_⟩
    · rcases hF with ⟨h1,h2,h3,h4,h5⟩
      exact ⟨h1,h2,h3,(fun i j hij=>h4 _ _ (fun he=>hij (e.injective he))),fun j=>h5 (e j)⟩
    · simp only [pairedOldChecks,decide_eq_true_eq] at hT ⊢
      exact fun j=>hT (e j)

end
end JSP960.TrueFourCycle

