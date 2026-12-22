module

public import TrueFourCycleMixedBraceChronology
public import BookJointSurvivalZeroCanonical
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.Actual
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.VisitUnique
noncomputable section
variable {Root V : Type*} [LinearOrder V] {g : Graph} {os : List Offer} {L : ℕ}

theorem timed_mixed_zero_action_source
    (P : Presentation (Address Root g os L) (Call Root g os L) g os)
    (k : ℕ) (Js : List (MixedJob (Address Root g os L) (Call Root g os L) V))
    {a : Action (Call Root g os L) (Address Root g os L)}
    (ha : a∈mixedTrace P k Js) :
    ∃ J∈Js,a∈mixedJobTrace P k J := by
  induction Js with
  | nil => simp [mixedTrace] at ha
  | cons J Js ih =>
      rw [mixedTrace,List.mem_append] at ha
      rcases ha with h|h
      · exact ⟨J,List.mem_cons_self,h⟩
      · obtain ⟨Q,hQ,hA⟩ := ih h
        exact ⟨Q,List.mem_cons_of_mem _ hQ,hA⟩

theorem actual_mixed_root_tag_nodup
    (hinit : ∀ T∈os,Eligible g T) (k : ℕ)
    (Js : List (MixedJob (Address Root g os L) (Call Root g os L) V))
    (hTags : (Js.map (fun J=>J.root.root)).Nodup)
    (hDepth : ∀ J∈Js,k+J.root.history.back.length≤L+1) :
    (mixedTrace (actualPresentation Root g os L hinit) k Js).Nodup := by
  let P := actualPresentation Root g os L hinit
  change (mixedTrace P k Js).Nodup
  induction Js with
  | nil => simp [mixedTrace]
  | cons J Js ih =>
      obtain ⟨hNot,hTail⟩ := List.nodup_cons.mp hTags
      have h₁ : (mixedJobTrace P k J).Nodup := by
        have H := timed_canonical_book_nodup J.get k J.cutoff [J.root] (by simp)
          (fun c hc=>by simpa only [List.mem_singleton.mp hc] using hDepth J List.mem_cons_self)
        change (timed J.get catalog nextCall k J.root J.cutoff).1.Nodup
        cases ht : (timed J.get catalog nextCall k J.root J.cutoff).2 <;>
          simpa [timedBook,ht] using H
      have h₂ := ih hTail (fun Q hQ=>hDepth Q (List.mem_cons_of_mem _ hQ))
      rw [mixedTrace, List.nodup_append']
      refine ⟨h₁,h₂,List.disjoint_left.mpr ?_⟩
      intro a ha hb
      obtain ⟨Q,hQ,hQA⟩ := timed_mixed_zero_action_source P k Js hb
      have H := (timed_canonical_action_root J.get k J.cutoff J.root ha).symm.trans
        (timed_canonical_action_root Q.get k Q.cutoff Q.root hQA)
      exact hNot (List.mem_map.mpr ⟨Q,hQ,H.symm⟩)

theorem actual_mixed_zero_extra_reads_unique
    (hinit : ∀ T∈os,Eligible g T) (k : ℕ)
    (Js : List (MixedJob (Address Root g os L) (Call Root g os L) V))
    (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (hEnabled : ∀ T∈os,enabled seed T=true)
    (hTags : (Js.map (fun J=>J.root.root)).Nodup)
    (hDepth : ∀ J∈Js,k+J.root.history.back.length≤L+1)
    (hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus)
    (hDis : ∀ J∈Js,∀ K∈Js,J.root≠K.root→Disjoint (physicalCall J.root).focus (physicalCall K.root).focus)
    (hZero : extraSnapshot (actualPresentation Root g os L hinit) seed seen
      (mixedTrace (actualPresentation Root g os L hinit) k Js)=∅) :
    PhysicalReadInjective (actualPresentation Root g os L hinit)
      (mixedTrace (actualPresentation Root g os L hinit) k Js) := by
  let P := actualPresentation Root g os L hinit
  let R : Set (Call Root g os L) := {r | ∃ J∈Js,J.root=r}
  have hR : ∀ J∈Js,J.root∈R := fun J hJ=>⟨J,hJ,rfl⟩
  exact zero_extra_physical_reads_unique P
    (fun T hT e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he)))
    (mixedTrace_chronology P k Js seen hSeen)
    (mixedTrace_causal P k Js (R,∅) hR)
    hCanon hSeed (fun c o ho=>hEnabled o.2.1 (P.sound c o ho).1)
    (by
      intro c o p ho hp he
      exact Prod.ext ((catalog_mem.mp ho).1.trans (catalog_mem.mp hp).1.symm) (Subtype.ext he))
    (by
      rintro r ⟨J,hJ,rfl⟩
      exact hSeen J hJ)
    (by
      rintro r ⟨J,hJ,rfl⟩ u ⟨K,hK,rfl⟩ hne
      exact hDis J hJ K hK hne)
    hZero (actual_mixed_root_tag_nodup hinit k Js hTags hDepth)

end
end JSP960.TrueFourCycle
