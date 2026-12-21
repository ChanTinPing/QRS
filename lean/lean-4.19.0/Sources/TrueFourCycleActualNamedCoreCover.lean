module

public import TrueFourCycleSharedCoreOneExtra
@[expose] public section

/-! The fixed declared read roster only has to cover the actual
retained ordinary birth types and the admitted exceptional types.
This is a pathwise check on a fixed roster, not a claim of independence
under conditioning on a roster chosen after seeing a sampled tape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline FirstRead PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C R : Type*} {g : Graph} {os : List Offer}

theorem actual_owned_brace_clean_firstRead_of_named_roster
    (P : Presentation O C g os) (offers : Finset Offer)
    {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S) (kind : O → Fin d)
    (hKind : ∀ o, (label (kind o)).val = P.kind o)
    (resources : R ↪ Edge) (owner : O → R)
    (hOwner : ∀ c o, o ∈ P.catalog c → resources (owner o) ∈ (P.data c).focus ∧
      resources (owner o) ∈ faceEdges (P.kind o))
    (core : Finset (Fin d)) (i : Fin d) (x : RawTwoTape d)
    (a b c : C) (t₁ t₂ t₃ : ℝ) (k : ℕ) (seen : Finset ℕ)
    (ha : coversFocus seen (P.data a).focus) (hb : coversFocus seen (P.data b).focus)
    (hc : coversFocus seen (P.data c).focus)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (seed : Finset Edge) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hOff : ∀ T ∈ os, T ∈ offers)
    (haS : (P.data a).focus ⊆ seed) (hbS : (P.data b).focus ⊆ seed)
    (hcS : (P.data c).focus ⊆ seed) :
    let hC := (actual_brace_trace_chronological_causal P label i x a b c
      t₁ t₂ t₃ seen k ha hb hc).1
    let L := hC.birthLog P hHost hCanon hSeed
    let lab : Fin d ↪ Offer := ⟨fun j => (label j).val,Subtype.val_injective.comp label.injective⟩
    ∀ ty : Fin (firstIntroductions seen (timelineVisits P
        (mixedTrace P k (mixedActualBraceJobs P label i x a b c t₁ t₂ t₃)))).length → Offer,
      (∀ u, faceVerts (ty u) = L.birthVertices u) →
      (L.retainedBirthTypes (L.repairMarks offers) ty ∪ admittedExceptionalTypes L offers)
        ⊆ core.map lab →
    NoConflict physicalOfOwned
      ((ownedActivePassiveBits kind owner core i (scanner (P.catalog ∘ P.next) k t₁ (P.catalog a))
        (scanner (P.catalog ∘ P.next) k t₂ (P.catalog b))
        (scanner (P.catalog ∘ P.next) k t₃ (P.catalog c))).run
        (x ∘ physicalOfOwned)).1 := by
  intro hC L lab ty hTy hRoster
  refine actual_owned_brace_clean_firstRead P offers label kind hKind resources owner hOwner
    core i x a b c t₁ t₂ t₃ k seen ha hb hc hHost hCanon seed hSeed hEnabled hOff haS hbS hcS ?_
  intro T hT e he f hf heK hfK hNe
  exact hRoster (genuine_shared_type_is_retained_birth_or_exceptional L
    (L.repairMarks offers) offers ty hTy (hOff T hT) (hHost T hT) (hEnabled T hT)
    he hf hNe heK hfK)

end
end JSP960.TrueFourCycle
