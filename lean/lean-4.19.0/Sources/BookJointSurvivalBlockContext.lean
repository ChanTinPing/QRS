module

public import BookJointSurvivalAssayEvidence
@[expose] public section

/-! Full untouched seed assays and the local context of each captured
native cutoff lie on the same actual positive-extra chronology. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

theorem Chronology.block_context
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full block early late : List (Action C O)}
    {roots : Set C} (h : Chronology P seen full) (hc : Causal P.next (roots,∅) full)
    (hEq : full = early++(block++late))
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers) :
    let L := h.birthLog P hHost hCanon hSeed
    let core := L.asResourceForest.retain (L.repairMarks offers)
    block ⊆ full ∧ Chronology P (advance P seen early) block ∧
      (∀ c o, Action.invoke c o ∈ block →
        P.kind o ∈ offers ∧ L.asEnrollment.admitted (P.kind o)) ∧
      (∀ c o, Action.invoke c o ∈ block → outsideCanonical P L core c) ∧
      (∀ c o, Action.read c o ∈ block → outsideCanonical P L core c) := by
  intro L core
  have hAll := h.actual_outside_parent_orientation P hHost hc hCanon hSeed hEnabled hRoots offers hOffer
  have hLog := h.birthLog_enrolled P hHost hCanon hSeed
  have hSub : block ⊆ full := by
    intro a ha
    rw [hEq]
    exact List.mem_append_right _ (List.mem_append_left _ ha)
  have hTail := (hEq ▸ h : Chronology P seen (early++(block++late))).suffix
  refine ⟨hSub,hTail.prefix P,?_,fun c o ho => hAll.2 c o (hSub ho),
    fun c o ho => hAll.1 c o (hSub ho)⟩
  intro c o ho
  have hf := h.invoked_face_known P (hSub ho)
  have hO := (P.sound c o hf.1).1
  exact ⟨hOffer _ hO,L.known_face_registered _ (hHost _ hO) (hLog.symm ▸ hf.2),hEnabled _ hO⟩

theorem untouched_seed_native {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    {root : C} {e : Edge} (hF : (P.data root).focus = {e})
    (hSeed : e ∈ L.seed) (hOff : e ∉ L.asResourceForest.retain (L.repairMarks offers)) :
    NativeFocus P L offers root := by
  intro x hx
  rw [hF] at hx
  obtain rfl := Finset.mem_singleton.mp hx
  exact ⟨Finset.mem_union_left _ hSeed,
    fun hm => hOff (BirthLog.marks_in_retained_core L offers hm),
    fun hn => (hn hSeed).elim⟩

theorem BirthLog.seed_resource_level {m : ℕ} (L : BirthLog m) {e : Edge} (he : e ∈ L.seed) :
    L.resourceRank e = 0 := by
  have hh := (Finset.mem_filter.mp (L.seedWithin he)).2
  simp [BirthLog.resourceRank,L.initRank _ hh.1,L.initRank _ hh.2]

noncomputable def AssayEvidence.untouched_seed {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    {root : C} {e : Edge}
    (hF : (P.data root).focus = {e})
    (he : e ∈ L.seed) (hOff : e ∉ L.asResourceForest.retain (L.repairMarks offers))
    (get : O → ℝ) (fuel : ℕ) (cutoff : ℝ)
    {seen : Finset ℕ} {full : List (Action C O)}
    (letCut : let xs := (timed get P.catalog P.next fuel root cutoff).1
      xs ⊆ full ∧ Chronology P seen xs ∧
        (∀ c o, Action.invoke c o ∈ xs →
          P.kind o ∈ offers ∧ L.asEnrollment.admitted (P.kind o)) ∧
        (∀ c o, Action.invoke c o ∈ xs →
          outsideCanonical P L (L.asResourceForest.retain (L.repairMarks offers)) c) ∧
        (∀ c o, Action.read c o ∈ xs →
          outsideCanonical P L (L.asResourceForest.retain (L.repairMarks offers)) c))
    (hCatalog : ∀ c o p, o ∈ P.catalog c → p ∈ P.catalog c → P.kind o = P.kind p → o = p) :
    AssayEvidence P L offers (L.repairMarks offers) full := by
  let S := L.seedPortSpec (L.repairMarks offers) e he hOff
  let xs := (timed get P.catalog P.next fuel root cutoff).1
  let core := L.asResourceForest.retain (L.repairMarks offers)
  have hNative := untouched_seed_native P L offers hF he hOff
  have hc : Causal P.next ({root},∅) xs := timed_causal _ _ _ _ _ _ ({root},∅) rfl
  have hFor := retained_assay_forward P L offers core (BirthLog.marks_in_retained_core L offers)
    (L.asResourceForest.retain_closed _) letCut.2.1 hc hNative letCut.2.2.1 letCut.2.2.2.1
    (by
      intro o ho i _ hPivot b hR
      rw [hF] at hPivot
      have hp := Finset.mem_singleton.mp hPivot
      exact hOff (hp ▸ L.asResourceForest.retain_closed _ _ hR _ (L.resourceParent_birth i b)))
  exact AssayEvidence.of_forward P offers S letCut.1 letCut.2.1 hc hF hNative
    (BirthLog.marks_in_retained_core L offers) letCut.2.2.2.2 hFor.1 hFor.2.1 hFor.2.2
    (by intro _ _ _ _ f hf; change (none : Option Edge) = some f at hf; cases hf)
    0 (fun x hx => by rw [hF] at hx; obtain rfl := Finset.mem_singleton.mp hx; exact BirthLog.seed_resource_level L he)
    hCatalog

end JSP960.BookJointSurvival.Timeline
