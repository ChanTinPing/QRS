module

public import TrueFourCyclePreplantedFirstAlias
public import TrueFourCycleConeOnlyFaces
@[expose] public section

/-! Physical/logical address agreement up to the first relative extra.
The core cover is fixed before assigning any clocks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C Rep : Type*} {g : Graph} {os : List Offer}

theorem preplanted_clock_keys_injOn_before_extra
    (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (offers core : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hCore : ∀ T∈os,faceEdges T⊆seed → T∈core)
    (hExtra : extraSnapshot P seed seen xs=∅) :
    Set.InjOn (physicalClockKey (Rep:=Rep))
      {q | ∃ c o,Action.read c o∈xs ∧ ∃ e∈(P.data c).focus,
        e∈faceEdges (P.kind o) ∧ ∃ r,q=coreOwnedClockKey core (P.kind o) e r} := by
  classical
  have hAll : within seen g.toFinset=seed := by
    apply Finset.Subset.antisymm _ hSeed
    intro e he
    by_contra hn
    have h₀ : e∈extraSnapshot P seed seen [] := by
      have hh : timelineVisits P ([] : List (Action C O))=[] := rfl
      simp only [extraSnapshot,advance_nil,hh,firstIntroductions,listedBirthEdges]
      simpa using Finset.mem_sdiff.mpr ⟨he,hn⟩
    have hs := extraSnapshot_monotone_append P hHost (xs:=[]) (ys:=xs)
      (show Chronology P seen ([]++xs) from h) hCanon hSeed
    have heE : e∈extraSnapshot P seed seen xs := by
      simpa only [List.nil_append] using hs h₀
    simp [hExtra] at heE
  intro q hq q' hq' hEq
  obtain ⟨c,o,ho,e,he,heF,r,rfl⟩ := hq
  obtain ⟨d,p,hp,f,hf,hfF,s,rfl⟩ := hq'
  have hKeys : P.kind o=P.kind p ∧ r=s := by
    simpa only [coreOwnedClockKey,physicalClockKey,Prod.mk.injEq] using hEq
  obtain ⟨hT,rfl⟩ := hKeys
  by_cases hIn : P.kind p∈core
  · simp [coreOwnedClockKey,hT,hIn]
  · have hOwn : e=f := by
      by_contra hn
      have hPos := preplanted_private_distinct_reads_force_extra P hHost h hc hCanon hAll hRoots offers
        core hOffer hCore ho hp he hf heF hfF hn hT hIn
      simp [hExtra] at hPos
    simp [coreOwnedClockKey,hT,hOwn]

theorem named_open_cone_covers_all_enabled_core_faces
    {L : ℕ} (a : ℕ) (vs : Fin (L+1) ↪ ℕ) (hA : ∀ i,a≠vs i) (hL : 3≤L)
    (original : Finset Edge) (hOriginal : conePathSeed a vs⊆original) (offers : Finset Offer)
    (hEnabled : ∀ T∈offers,enabled original T=true) :
    ∀ T∈offers,faceEdges T⊆conePathCore a vs →
      T∈offers.filter (fun U => decide (∃ j : Fin L,faceVerts U={a,vs j.castSucc,vs j.succ})) := by
  classical
  intro T hT hF
  have h := only_declared_path_faces_are_enabled a vs hA hL T original hOriginal hF (hEnabled T hT)
  exact Finset.mem_filter.mpr ⟨hT,decide_eq_true h⟩

end
end JSP960.TrueFourCycle

