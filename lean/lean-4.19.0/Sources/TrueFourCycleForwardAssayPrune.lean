module

public import TrueFourCycleForwardPaidCompilation
public import BookJointSurvivalBanPrune
@[expose] public section

/-! Marked catalogue pruning in a forward assay. Future/equal paid
marks are never positively invoked, even though an eager list can
read their clocks. Only older core types need the actual geometric
non-invocation certificate. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.Catalog
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem forward_assay_future_bans_need_no_ancestry
    {Root₁ Root₂ : Type*} {g : Graph} {os : List Offer} {L₁ L₂ : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (oldB futureB : Finset Offer) (p : OfferType os → ℝ) (hPrio : Function.Injective p)
    (fuel : ℕ) (t : ℝ)
    (c : Call Root₁ g os L₁) (d : Call Root₂ g (trimOffers os (oldB∪futureB)) L₂)
    (hMatch : TrimMatch (oldB∪futureB) c d)
    (hOld : ∀ a o, Action.invoke a o ∈ (timed (fun o => p o.2) catalog nextCall fuel c t).1 →
      o.2.val∉oldB)
    (hFuture : ∀ T : OfferType os, T.val∈futureB → t≤p T) :
    let old := timed (fun o => p o.2) catalog nextCall fuel c t
    let new := timed (fun o => p (thinType (oldB∪futureB) o.2)) catalog nextCall fuel d t
    ((reads new.1).map (fun o => thinType (oldB∪futureB) o.2)).Perm
      (((reads old.1).filter (fun o => decide (o.2.val∉oldB∪futureB))).map Prod.snd) ∧
      new.2=old.2 := by
  apply retained_assay_trim_reset hinit (oldB∪futureB) p hPrio fuel t c d hMatch
  intro a o hO hB
  rcases Finset.mem_union.mp hB with h|h
  · exact hOld a o hO h
  · have hlt := timed_invocation_below_top (fun o => p o.2) catalog nextCall fuel c t hO
    exact (not_lt_of_ge (hFuture o.2 h)) hlt

/-- An actual branch at *its own* birth priority, rather than at the
successor priority used by an older native chain assay. Two retained
forward children can both be present: if they are later, neither is
invoked. The statement leaves only genuine backwards interference
through nonnative/exceptional candidates for the stopped core to pay. -/
theorem forward_assay_no_inward_retained_child_at_own_mark
    {O C : Type*} {g : Graph} {os : List Offer} {m : ℕ}
    (P : JSP960.BookSingleSurvival.Actual.Presentation O C g os)
    (L : BirthLog m) (offers : Finset Offer) (core : Finset Edge)
    (hM : L.repairMarks offers⊆core)
    (hClosed : ∀ e∈core, ∀ f,L.resourceParent e=some f → f∈core)
    (root : C) (prio : Offer → ℝ) (t : ℝ) (fuel : ℕ) (seen : Finset ℕ)
    (hRoot : coversFocus seen (P.data root).focus)
    (hNative : NativeFocus P L offers root)
    (hAd : ∀ c o,Action.invoke c o∈(timed (prio ∘ P.kind) P.catalog P.next fuel root t).1 →
      P.kind o∈offers ∧ L.asEnrollment.admitted (P.kind o))
    (hOutside : ∀ c o,Action.invoke c o∈(timed (prio ∘ P.kind) P.catalog P.next fuel root t).1 →
      outsideCanonical P L core c)
    (hRetFuture : ∀ T (j : Fin m), faceVerts T=L.birthVertices j →
      edge (L.parent j false) (L.parent j true)∈(P.data root).focus →
      (∃ b,L.bornEdge j b∈core) → t≤prio T) :
    let xs := (timed (prio ∘ P.kind) P.catalog P.next fuel root t).1
    ForwardEntering P L.asResourceForest xs ∧
      (∀ c o,Action.read c o∈xs → c=root ∨ OutsideCaller P L core c) ∧
      (∀ c o,Action.invoke c o∈xs →
        ∃ j : Fin m,faceVerts (P.kind o)=L.birthVertices j ∧
          edge (L.parent j false) (L.parent j true)∈(P.data c).focus ∧
          (P.data (P.next o)).focus={L.bornEdge j false,L.bornEdge j true} ∧
          OutsideCaller P L core (P.next o)) := by
  intro xs
  have hC := timed_safe P (prio ∘ P.kind) fuel root t seen hRoot
  have hCausal := timed_causal (prio ∘ P.kind) P.catalog P.next fuel root t ({root},∅) rfl
  refine retained_assay_forward P L offers core hM hClosed hC hCausal hNative hAd hOutside ?_
  intro o ho j hType hPivot b hCore
  have hb := timed_invocation_below_top (prio ∘ P.kind) P.catalog P.next fuel root t ho
  exact (not_lt_of_ge (hRetFuture (P.kind o) j hType hPivot ⟨b,hCore⟩)) hb


end
end JSP960.TrueFourCycle

