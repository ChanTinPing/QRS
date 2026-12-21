module

public import TrueFourCycleNativeLateLongFreshNamedBank
public import TrueFourCycleNativeLateMixedBankLayout
@[expose] public section

/-! The union of the named-port reserve and the old private
entrance reserve is genuinely unopened by the same initial
sweep. This is a statement about its literal recorded keys,
not a probability given a subsequent event. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open AnnotatedProgram Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} [Fintype Rep] {g : Graph} {os : List Offer} {B L : ℕ}
local instance : DecidableEq (OfferType os × Rep) := Classical.decEq _

theorem actual_long_fresh_named_and_private_reserve_avoids_old_reads
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (τ : Fin L→OfferType os) (ban : Finset Offer)
    (seed : Finset Edge) (seen : Finset ℕ) (q : ℕ)
    (Js : List (ScopedStage Root g os B Rep))
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[])
    (hCap : ∀ J∈Js,q+J.root.history.back.length≤B)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (x : ScopeKeys g os B ban Rep→ℝ)
    (fresh : Finset (Fin L)) (dir : fresh→Bool)
    (hh : ∀ j : fresh,coneIncomingCharge v vs (dir j) j.val⊆g.toFinset)
    (r : fresh→Rep)
    (deep : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (hNE : ∀ e w,(e,w)∈deep→w≠[]) :
    let P := actualPresentation Root g os B hinit
    let U := scopedCatalogueAnswerHistory catalog seed ban q Js
    let V := U.stopAtMarkerGuard (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) []
    let old := (V.run x).1
    let R := (V.queryProgram.run x).1
    let tag (z : fresh×Bool) := canonicalConePaidTag v vs (dir z.1) z.1.val (hh z.1) z.2
    let ports := Finset.univ.image tag
    let named := Finset.univ.image (fun j : fresh=>(τ j.val,r j))
    let late := singletonEntranceScope ban ports∪deep
    let read := outsideSelectedNamedAndPrivateCones (B:=B) ban late named
    (∀ j∈fresh,∀ rep : Rep,((.inl (τ j),rep) : ScopeKeys g os B ban Rep)∉R) →
    (∀ j∈fresh,∀ b : Bool,∀ a∈coneIncomingCharge v vs b j,
      ∀ T∈os,a∈faceEdges T → ¬faceEdges T⊆seed →
        ∀ c o,Action.read c o∈old → (o : Address Root g os B).2.val≠T) →
    (∀ e w,(e,w)∈deep→¬OldPrivateReadWord seed ban e old w) →
    ∀ u∈R,u∈read := by
  classical
  intro P U V old R tag ports named late read hNamed hCone hDeep u hu
  have hNo (e) (he : e∈ports) (T) (hT : T∈os) (hET : e.val∈faceEdges T)
      (hT₀ : ¬faceEdges T⊆seed) :
      ∀ c o,Action.read c o∈old→(o : Address Root g os B).2.val≠T := by
    obtain ⟨⟨j,b⟩,_,rfl⟩ := Finset.mem_image.mp he
    exact hCone j.val j.property (dir j) (tag (j,b)).val
      (canonical_cone_paid_tag_mem v vs (dir j) j.val (hh j) b) T hT hET hT₀
  have hN (e w) (h : (e,w)∈late) : w≠[] := by
    rcases h with h|h
    · have hh : w.length=1 := h.2
      exact fun hz=>by simp [hz] at hh
    · exact hNE e w h
  have hMissing (e w) (h : (e,w)∈late) : ¬OldPrivateReadWord seed ban e old w := by
    rcases h with h|h
    · obtain ⟨hE,hLen⟩ := h
      change w.length=1 at hLen
      cases w with
      | nil => simp at hLen
      | cons T w =>
        have hNil : w=[] := by simp at hLen; exact hLen
        subst w
        intro hRead
        obtain ⟨c,o,hR,hTag,hFace⟩ :=
          old_singleton_private_entrance_really_reads_incident_offcore_type seed ban e old T hRead
        obtain ⟨hT,hOut⟩ := (mem_trim_iff os ban T.val).mp (List.mem_toFinset.mp T.property)
        exact hNo e hE T.val hT hFace (fun h=>hOut ((hBan T.val hT).mpr h)) c o hR hTag
    · exact hDeep e w h
  have hPriv := true_answer_sweep_private_cones_unread hinit seed seen ban q Js hRoot hWord hCap hAll
    x late hN hMissing u hu
  refine Finset.mem_sdiff.mpr ⟨hPriv,?_⟩
  intro hRead
  obtain ⟨p,hP,hU⟩ := Finset.mem_image.mp hRead
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hP
  exact hNamed j.val j.property (r j) (hU.symm ▸ hu)

end
end JSP960.TrueFourCycle

