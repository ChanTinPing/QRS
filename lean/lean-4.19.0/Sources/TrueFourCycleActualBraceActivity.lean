module

public import TrueFourCycleActualBraceRecipe
@[expose] public section

/-! No measurably chosen path is assumed: if the actual first brace is
nonzero, one of its two real end answers is positive and the other
negative, so an authentic paired pivotal path exists in the literal
six-job array, with that fixed physical pivot. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem actual_brace_first_pair_agrees_off_pivot
    {d : ℕ} {os : List Offer} (label : Fin d ≃ OfferType os) (i : Fin d)
    (x : OfferType os × Fin 2 → ℝ) {T : Offer} (hT : T ≠ (label i).val) :
    queryClock label (hybrid (braceTape label x) d) T =
      queryClock label (hybrid (pointSwap i (braceTape label x)) d) T := by
  have hf : hybrid (braceTape label x) d = fun j => braceTape label x (j,false) := by
    funext j
    simp only [hybrid,j.isLt,ite_true]
  rw [hf,brace_hybrid_slot_eq label i x,brace_swapped_full_slot_eq]
  by_cases h : T ∈ os.toFinset
  · have hi : label.symm ⟨T,h⟩ ≠ i := by
      intro he
      apply hT
      have ha := congrArg (fun j => (label j).val) he
      simpa using ha
    simp [rawReplicaPriority,liftBracePick,h,hi]
  · simp [rawReplicaPriority,h]

theorem actual_six_brace_nonzero_has_pivotal_path
    {O C : Type*} {g : Graph} {os : List Offer} (P : Presentation O C g os)
    {d : ℕ} (label : Fin d ≃ OfferType os) (i : Fin d)
    (x : OfferType os × Fin 2 → ℝ) (a b c : C) (t₁ t₂ t₃ : ℝ) (k : ℕ) :
    let A := queryClock label (hybrid (braceTape label x) d) ∘ P.kind
    let A' := queryClock label (hybrid (pointSwap i (braceTape label x)) d) ∘ P.kind
    let jobs := mixedActualBraceJobs P label i (braceTape label x) a b c t₁ t₂ t₃
    let row := P.catalog a
    (scannerVisits (P.catalog ∘ P.next) A k t₁ row).2 ≠
      (scannerVisits (P.catalog ∘ P.next) A' k t₁ row).2 →
    ∃ left right : O → ℝ, MixedJob.mk left a t₁ ∈ jobs ∧ MixedJob.mk right a t₁ ∈ jobs ∧
      ∃ path, PairedPivotPath (P.catalog ∘ P.next) P.kind (label i).val k left right t₁ row path := by
  intro A A' jobs row h
  have hAg (o : O) (ho : P.kind o ≠ (label i).val) : A o = A' o :=
    actual_brace_first_pair_agrees_off_pivot label i x ho
  have hL : MixedJob.mk A a t₁ ∈ jobs := by
    change _ ∈ (MixedJob.mk A a t₁)::_
    exact List.mem_cons_self
  have hR : MixedJob.mk A' a t₁ ∈ jobs := by
    change _ ∈ (MixedJob.mk A a t₁)::(MixedJob.mk A' a t₁)::_
    exact List.mem_cons_of_mem _ List.mem_cons_self
  cases hA : (scannerVisits (P.catalog ∘ P.next) A k t₁ row).2 <;>
    cases hA' : (scannerVisits (P.catalog ∘ P.next) A' k t₁ row).2
  · exact (h (hA.trans hA'.symm)).elim
  · exact ⟨A',A,hR,hL,paired_pivot_path_of_signed_difference (P.catalog ∘ P.next) P.kind
      (label i).val k A' A (fun o ho => (hAg o ho).symm) t₁ row hA' hA⟩
  · exact ⟨A,A',hL,hR,paired_pivot_path_of_signed_difference (P.catalog ∘ P.next) P.kind
      (label i).val k A A' hAg t₁ row hA hA'⟩
  · exact (h (hA.trans hA'.symm)).elim

theorem rawReplicaPriority_injective_on_offers {os : List Offer} {W : ℕ}
    (x : OfferType os × Fin W → ℝ) (h : Function.Injective x) (pick : Offer → Fin W) :
    Function.Injective (fun T : OfferType os => rawReplicaPriority os x pick T.val) := by
  intro A B hAB
  simp only [rawReplicaPriority_on_type] at hAB
  exact congrArg Prod.fst (h hAB)

end
end JSP960.TrueFourCycle

