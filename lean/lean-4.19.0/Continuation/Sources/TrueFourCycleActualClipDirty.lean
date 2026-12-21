module

public import TrueFourCycleThreeGateStoppedAnnealed
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section

/-- A dirty all-off singleton is covered by the same stopped priced
packet as a three-query event, through the first job prefix. No new
independence or charging of extra observed roots is asserted. -/
theorem clipping_singleton_extra_into_three_jobs
    {g : Graph} {os : List Offer} {B : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (k : ℕ)
    (x : OfferType os→ℝ) (e : HostEdge g)
    (seen : Finset ℕ) (seed : Finset Edge)
    (hCover : coversFocus seen ({e.val}:Finset Edge))
    (hCanon : ∀ a∈g.toFinset,a.1<a.2) (hSeed : seed⊆within seen g.toFinset) :
    let P := actualPresentation (Fin 3) g os B hinit
    let c := rootCall (os:=os) (L:=B) (0:Fin 3) {e}
    let Js := threePhysicalGateJobs (L:=B) x e e e 0
    (extraSnapshot P seed seen (timed (x ∘ Prod.snd) catalog nextCall k c 1).1).card ≤
      (extraSnapshot P seed seen (mixedTrace P k Js)).card := by
  intro P c Js
  have hNow : ∀ J∈Js,coversFocus seen (P.data J.root).focus := by
    intro J hJ
    simp only [Js,threePhysicalGateJobs,List.mem_cons,List.not_mem_nil,or_false] at hJ
    rcases hJ with rfl|rfl|rfl <;> simpa [P,actualPresentation,physicalCall,physicalFocus,rootCall] using hCover
  have hT := mixedTrace_chronology P k Js seen hNow
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun u hu=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) u (mem_faceEdges.mp hu))
  let Q := (timed (x ∘ Prod.snd) catalog nextCall k c 1).1
  have hSplit : ∃ tail,mixedTrace P k Js=Q++tail := by
    refine ⟨mixedTrace P k Js.tail,?_⟩
    rfl
  obtain ⟨tail,ht⟩ := hSplit
  rw [ht] at hT ⊢
  exact Finset.card_le_card (extraSnapshot_monotone_append P hHost hT hCanon hSeed)

end
end JSP960.TrueFourCycle
