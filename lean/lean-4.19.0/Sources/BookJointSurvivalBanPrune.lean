module

public import BookJointSurvivalRetainedScaffold
@[expose] public section

/-! In every required forward assay the retained birth clocks are
merely eligible reads, never actual invocations. Deleting them has
exactly the required semantics before replacing the common tape. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog

noncomputable local instance : DecidableEq Offer := Classical.decEq _

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

theorem repair_assay_does_not_invoke_retained_types {m : ℕ} (L : BirthLog m)
    (marks : Finset Edge) (birthType : Fin m → Offer)
    (hType : ∀ i, faceVerts (birthType i) = L.birthVertices i)
    {xs : List (Action C O)}
    (hMove : ∀ c o, Action.invoke c o ∈ xs →
      ∃ k : Fin m, faceVerts (P.kind o) = L.birthVertices k ∧
        edge (L.parent k false) (L.parent k true) ∈ (P.data c).focus ∧
        (P.data (P.next o)).focus = {L.bornEdge k false,L.bornEdge k true} ∧
        OutsideCaller P L (L.asResourceForest.retain marks) (P.next o)) :
    ∀ c o, Action.invoke c o ∈ xs → P.kind o ∉ L.retainedBirthTypes marks birthType := by
  intro c o ho hBad
  obtain ⟨i,hi,hEq⟩ := Finset.mem_image.mp hBad
  obtain ⟨b,hb⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨k,hK,_,hF,hO⟩ := hMove c o ho
  have hIndex : i = k := L.birthVertices_injective ((hType i).symm.trans
    ((congrArg faceVerts hEq).trans hK))
  subst i
  have hx : L.bornEdge k b ∈ (P.data (P.next o)).focus := by
    rw [hF]
    cases b <;> simp
  exact (hO _ hx).2 hb

/-- Static removal plus fresh-root reset, on the genuine clock tape.
The finite chronological capture supplies the non-invocation
condition here; it is not an independent probability approximation. -/
theorem retained_assay_trim_reset {Root₁ Root₂ : Type*} {L₁ L₂ : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T) (ban : Finset Offer)
    (p : OfferType os → ℝ) (hPrio : Function.Injective p)
    (fuel : ℕ) (t : ℝ)
    (c : Call Root₁ g os L₁) (d : Call Root₂ g (trimOffers os ban) L₂)
    (hMatch : TrimMatch ban c d)
    (hSafe : ∀ a o, Action.invoke a o ∈ (timed (fun o => p o.2) catalog nextCall fuel c t).1 →
      o.2.val ∉ ban) :
    let old := timed (fun o => p o.2) catalog nextCall fuel c t
    let new := timed (fun o => p (thinType ban o.2)) catalog nextCall fuel d t
    ((reads new.1).map (fun o => thinType ban o.2)).Perm
      (((reads old.1).filter (fun o => decide (o.2.val ∉ ban))).map Prod.snd) ∧
      new.2 = old.2 := by
  classical
  intro old new
  let keep := fun (_ : Call Root₁ g os L₁) (o : Address Root₁ g os L₁) => decide (o.2.val ∉ ban)
  have hLocal (a : Call Root₁ g os L₁) (o : Address Root₁ g os L₁) (ho : o ∈ catalog a)
      (q : Address Root₁ g os L₁) (hq : q ∈ catalog a) (he : p o.2 = p q.2) : o = q :=
    Prod.ext ((catalog_mem.mp ho).1.trans (catalog_mem.mp hq).1.symm) (hPrio he)
  have hPruned := timed_prune_of_keep_invoked (fun o => p o.2) catalog nextCall keep hLocal fuel c t
    (fun a o ho => by simpa [keep] using hSafe a o ho)
  have hNew := timed_trim_reset ban hinit p hPrio fuel t c d hMatch
  change ((reads (timed (fun o => p o.2) (trimCatalog ban) nextCall fuel c t).1).map Prod.snd).Perm
      ((reads new.1).map (fun o => thinType ban o.2)) ∧
        (timed (fun o => p o.2) (trimCatalog ban) nextCall fuel c t).2 = new.2 at hNew
  change timed (fun o => p o.2) (trimCatalog ban) nextCall fuel c t =
    (old.1.filter (retainAction keep),old.2) at hPruned
  rw [hPruned] at hNew
  have hf (ls : List (Action (Call Root₁ g os L₁) (Address Root₁ g os L₁))) :
      reads (ls.filter (retainAction keep)) =
        (reads ls).filter (fun o => decide (o.2.val ∉ ban)) := by
    induction ls with
    | nil => rfl
    | cons a ls ih =>
      cases a with
      | read c o =>
        by_cases ho : o.2.val ∈ ban
        · simpa [keep,retainAction,ho] using ih
        · simpa [keep,retainAction,ho] using congrArg (List.cons o) ih
      | invoke c o =>
        rw [List.filter_cons]
        split <;> simpa only [reads,List.filterMap_cons] using ih
  exact ⟨(hf old.1 ▸ hNew.1).symm,hNew.2.symm⟩

end JSP960.BookJointSurvival.Timeline
