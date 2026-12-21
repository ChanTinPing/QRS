module

public import TrueFourCycleNativeLateTetraTrimBudget
public import TrueFourCycleNativeLateTetraExteriorPrice
@[expose] public section

/-! Extract both deterministic tetra bounds from one admitted
literal old trace: the canonical enlarged trim loses at most
78 incident choices, and its certified paid depth has at most
443 missing slots. The certificate is only used to establish
deterministic parameters of the fixed chart. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open AnnotatedProgram Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 12000000 in
theorem literal_old_tetra_chart_deterministic_budgets
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (hSix : seed.card=6) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (hQ : q≤B) (hB : 0<B)
    (Js : List (ScopedStage Root g os B Bool)) (hJs : 0<Js.length)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[] ∧ J.root.parent=none)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (hRaw : ∀ j : Fin Js.length,¬RawReach (x∘scopedStageClock seed ban Js[j.val]) catalog nextCall q
      Js[j.val].root Js[j.val].horizon)
    (rows : Finset (ℕ×Edge)) (M : Finset Edge) (hM : M.card≤20)
    (fallback : HostEdge g) (oldBan : Finset Offer) (core : Finset Edge)
    (hOldBan : ∀ T∈os,T∈oldBan↔faceEdges T⊆core)
    (b s l w : ℕ) (hS : s≤w-(l-1)) :
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let U := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard guard []
    let old := (U.run x).1
    let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
    let hh (T : Offer) (ht : T∈os) : faceEdges T⊆g.toFinset :=
      fun f hf=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T ht)) f (mem_faceEdges.mp hf))
    ∀ H : Chronology P seen old,
    let L := H.birthLog P hh hCanon hs
    let W := fun a=>(decodedOldRosterWord (os:=os) seed ban rows M a).reverse
    let tag (z : M) := decodedOldRosterAttachment (os:=os) seed ban rows M fallback z.val
    let A := retainedInteriorRoster M W tag
    L.extra=∅ → extraSnapshot P seed seen old=∅ →
    retainedPhysicalBirthRows L M=rows → M⊆L.ordinary →
    core=preplantRetainedPairs L (L.retainedBirths M)→
    b=(L.retainedBirths M).card →
    (∀ e,(incidence (os.toFinset\(trimOffers os oldBan).toFinset) e).card≤78) ∧
    b+s-443≤A.card+(deepPrivateSlots l w).card := by
  intro P guard U old hs hh H L W tag A hEx hClean hRows hMO hCore hOld
  have hBan' (T : Offer) (hT : T∈os) : T∈oldBan↔
      faceEdges T⊆preplantRetainedPairs L (L.retainedBirths M) := by
    rw [hOldBan T hT,←hCore]
  obtain ⟨_,_,hPaid,_,_,_⟩ := literal_old_paid_bank_chronology_and_actual_rows (B':=B)
    hinit seed seen ban q hQ hB Js hJs hRoot hCanon hAll hBan x hRaw rows M fallback oldBan
    H hClean hRows hMO hBan'
  refine ⟨?_,tetra_exterior_fixed_payment_depth M.card b s A.card l w hM ?_ hS⟩
  · intro e
    exact old_declared_tetra_trim_removes_at_most_78_per_row L M hEx hSix hM
      (actualBirthType hinit seen old) (canonical_actual_birth_verts hinit hh H hCanon hs)
      os oldBan hBan' e
  · rwa [hOld]

end
end JSP960.TrueFourCycle
