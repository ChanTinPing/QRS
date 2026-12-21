module

public import TrueFourCycleNativeLateOldNamedPaidRank
public import TrueFourCycleNativePrefixEndpointRoot
@[expose] public section

/-! A paid old named invocation identifies a real directional
root, never the closure-root phase. The argument walks back
through the named ancestors to the first admitted named gate,
so no ordering from an unchosen phase is used. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C : Type*} {g : Graph} {os : List Offer} {L : ℕ}

theorem named_prefix_with_invocation_has_named_root_candidate
    (P : Presentation O C g os) (seed : Finset Edge) (seen : Finset ℕ)
    (r : C) (xs : List (Action C O)) (hChron : Chronology P seen xs) (c : C) (o : O)
    (hReach : NamedPrefixReach P seed {r} xs c) (hInvoke : Action.invoke c o∈xs)
    (hNamed : faceEdges (P.kind o)⊆seed) :
    ∃ a∈P.catalog r,faceEdges (P.kind a)⊆seed := by
  induction hReach generalizing o with
  | root hr =>
    obtain rfl := Set.mem_singleton_iff.mp hr
    exact ⟨o,(hChron.invoked_face_known P hInvoke).1,hNamed⟩
  | @next c a hc ha hA ih =>
    exact ih a ha hA

theorem actual_named_payment_uses_a_directional_root
    (P : Presentation O C g os) (seed : Finset Edge) (seen : Finset ℕ)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hL : 2≤L)
    (τ : Fin L→Offer) (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    (hCore : ∀ T∈os,faceEdges T⊆seed→∃ j,τ j=T)
    (r : C) (mode : Option Bool)
    (hR : (P.data r).focus⊆{coneInitialPort v vs mode})
    (xs : List (Action C O)) (hChron : Chronology P seen xs) (c : C) (o : O)
    (hReach : NamedPrefixReach P seed {r} xs c) (hInv : Action.invoke c o∈xs)
    (hNamed : faceEdges (P.kind o)⊆seed) :
    ∃ dir,mode=.some dir ∧ (P.data r).focus={coneSpoke v vs (if dir then 0 else Fin.last L)} := by
  obtain ⟨a,hA,hA'⟩ := named_prefix_with_invocation_has_named_root_candidate P seed seen r xs hChron
    c o hReach hInv hNamed
  obtain ⟨j,hj⟩ := hCore (P.kind a) (P.sound r a hA).1 hA'
  obtain ⟨e,he,hEdge⟩ := (P.sound r a hA).2.2
  have hAt : e=coneInitialPort v vs mode := Finset.mem_singleton.mp (hR he)
  cases mode with
  | none =>
    change e=conePathClosure vs at hAt
    have hE : conePathClosure vs∈faceEdges (τ j) := by rw [hj]; exact hAt ▸ mem_faceEdges.mpr hEdge
    exact (cone_closure_not_in_named_gate v vs hv hL (τ j) j (hτ j) hE).elim
  | some dir =>
    change e=coneSpoke v vs (if dir then 0 else Fin.last L) at hAt
    refine ⟨dir,rfl,Finset.Subset.antisymm hR ?_⟩
    exact Finset.singleton_subset_iff.mpr (hAt ▸ he)

end
end JSP960.TrueFourCycle
