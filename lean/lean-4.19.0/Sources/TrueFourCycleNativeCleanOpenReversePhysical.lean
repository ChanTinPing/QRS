module

public import TrueFourCycleNativeCleanSixNamedReplay
@[expose] public section

/-! The reverse direction for one literal clean open-core mark:
nonzero score forces a fully enrolled real preplant and exactly
one physical excess on the original action history. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d L : ℕ}

set_option maxHeartbeats 20000000 in
theorem clean_open_effective_mark_has_exactly_one_original_extra
    (hinit : ∀ U∈os,Eligible g U) (T : Offer)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i) (hL : 3≤L)
    (hT : faceVerts T={v,xs 0,xs (Fin.last L)})
    (hInd : within (conePathVertices v xs) g.toFinset=conePathCore v xs)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (ban : Finset Offer)
    (hBan : ∀ U∈os,U∈ban↔faceEdges U⊆conePathCore v xs)
    (hNamed : ∀ U∈os,U∈ban↔∃ j,(τ j).val=U)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (u : EffectiveScopedBase g os B ban) (q : ℕ) (hLen : 0<B) (hCap : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (hBFocus : ∀ j,(physicalCall (r j)).focus⊆faceEdges T)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆conePathCore v xs)
    (hStart : ∀ j,(r j).history.back=[] ∧ (r j).parent=none)
    (hSup : ∀ j,supportedFocus (r j))
    (hF₀ : (physicalCall (r 0)).focus={coneSpoke v xs 0})
    (hF₁ : (physicalCall (r 1)).focus={coneSpoke v xs (Fin.last L)})
    (e : HostEdge g) (he : e.val=conePathClosure xs) (tag : Root)
    (hR₂ : r 2=rootCall tag {e})
    (x : ScopeKeys g os B ban Bool→ℝ) :
    let seed := conePathCore v xs
    let seen := conePathVertices v xs
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let sc := logicalMarkerOf (Root:=Root) seed ban
    let Js := sixGroupedPhysicalStages phys (raw u) r t
    let P := actualPresentation Root g os B hinit
    let J := Js.map (fromScopedStage seed ban x)
    let old := mixedTrace P q J
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    extraSnapshot P seed seen old=∅ →
    (∃ c a,Action.read c a∈old ∧ sc a=u) →
    activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num x)≠0 →
    (extraSnapshot P (faceEdges T) (faceVerts T) old).card=1 ∧
      extraSnapshot P (faceEdges T) (faceVerts T) old⊆seed := by
  classical
  intro seed seen raw num sc Js P J old f hClean hRead hNon
  let Job := sixScopedPhysicalJob seed ban phys (raw u) r t x
  have hJ : J=List.ofFn Job := six_grouped_jobs_eq_physical_jobs seed ban phys (raw u) r t x
  have hSeen : ∀ Y∈J,coversFocus (faceVerts T) (P.data Y.root).focus := by
    intro Y hY
    rw [hJ] at hY
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hY
    intro e he
    have hh : e∈within (faceVerts T) g.toFinset := hSeed (hBFocus _ he)
    exact (Finset.mem_filter.mp hh).2
  have hC := mixedTrace_chronology P q J (faceVerts T) hSeen
  have hReplay := clean_six_actual_owner_replays_all_named_invocations hinit seed seen ban hCanon hInd hBan
    phys localOrd u q hLen hCap r t hFocus hStart hSup x hClean hRead
  have hInv := nonzero_open_brace_named_coverage_in_original hinit ban v xs hV hL τ hτ hNamed x
    num (num u) q r t hF₀ hF₁ (hSup 0) (hSup 1) e he tag hR₂ old
    (by simpa only [Equiv.symm_apply_apply] using hReplay) hNon
  exact covered_clean_open_cone_has_exactly_one_true_extra P hHost hC hCanon hSeed v xs hV hL hT hInd
    (fun j=>(τ j).val) hτ (fun j=>by
      obtain ⟨c,a,ha,he⟩ := hInv j
      exact ⟨c,a,ha,congrArg Subtype.val he⟩) hClean

end
end JSP960.TrueFourCycle

