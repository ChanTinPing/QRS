module

public import TrueFourCycleSharedEagerContact
@[expose] public section

/-! Ordinary entered prefixes preserve their seed colour. Thus a
cross-colour eager contact cannot appear on a zero-extra ledger, even
when the recorded pivot is only read in the other ledger. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Actual
noncomputable section

variable {m : ℕ} {O C : Type*} {g : Graph} {os : List Offer}

def focusHasSeedColour (L : BirthLog m) (hP : ∀ i, pivotResource L i ∈ L.ordinary)
    (d k : SeedTag L.seed) (focus : Finset Edge) : Prop :=
  ∀ e ∈ focus, e ∈ L.ordinary ∧
    edgeColour (BirthLog.ordinaryOnly L hP) (ordinaryOnly_extra_empty L hP) d e = k

def ordinaryCallStep (P : Presentation O C g os) (L : BirthLog m) (c c' : C) : Prop :=
  ∃ o ∈ P.catalog c, faceEdges (P.kind o) ⊆ L.ordinary ∧ P.next o = c'

theorem seed_colour_at_root (L : BirthLog m) (hP : ∀ i, pivotResource L i ∈ L.ordinary)
    (d k : SeedTag L.seed) : focusHasSeedColour L hP d k {k.val} := by
  intro e he
  have he' := Finset.mem_singleton.mp he
  subst e
  exact ⟨Finset.mem_union_left _ k.prop,
    Subtype.ext (edgeColour_seed (BirthLog.ordinaryOnly L hP) (ordinaryOnly_extra_empty L hP) d k.prop)⟩

theorem ordinaryCallStep_preserves_colour (P : Presentation O C g os) (L : BirthLog m)
    (hP : ∀ i, pivotResource L i ∈ L.ordinary) (d k : SeedTag L.seed)
    (hEnabled : ∀ T ∈ os, enabled L.seed T = true) {c c' : C}
    (hcol : focusHasSeedColour L hP d k (P.data c).focus)
    (hStep : ordinaryCallStep P L c c') :
    focusHasSeedColour L hP d k (P.data c').focus := by
  obtain ⟨o,ho,hOrd,rfl⟩ := hStep
  have hs := P.sound c o ho
  obtain ⟨e,he,hE⟩ := hs.2.2
  have had : L.asEnrollment.admitted (P.kind o) :=
    ⟨hOrd.trans Finset.subset_union_left,hEnabled _ hs.1⟩
  have hB : L.asEnrollment.birthFace (P.kind o) := by
    by_contra hn
    obtain ⟨q,hq,hEx⟩ := exceptional_has_extra had hn
    have hDis : Disjoint L.ordinary L.extra := Finset.disjoint_sdiff
    exact Finset.disjoint_left.mp hDis (hOrd hq) hEx
  obtain ⟨j,hJ⟩ := birth_face_is_monochrome L hP d hB
  have hEq : j = k := (hJ e (mem_faceEdges.mpr hE)).symm.trans (hcol e he).2
  intro f hf
  have hf' : f ∈ faceEdges (P.kind o) := by
    rw [P.childFocus c o ho] at hf
    exact (Finset.mem_sdiff.mp hf).1
  exact ⟨hOrd hf',(hJ f hf').trans hEq⟩

theorem ordinaryCallPath_preserves_colour (P : Presentation O C g os) (L : BirthLog m)
    (hP : ∀ i, pivotResource L i ∈ L.ordinary) (d k : SeedTag L.seed)
    (hEnabled : ∀ T ∈ os, enabled L.seed T = true) {c c' : C}
    (hcol : focusHasSeedColour L hP d k (P.data c).focus)
    (hPath : Relation.ReflTransGen (ordinaryCallStep P L) c c') :
    focusHasSeedColour L hP d k (P.data c').focus := by
  induction hPath with
  | refl => exact hcol
  | tail h h' ih => exact ordinaryCallStep_preserves_colour P L hP d k hEnabled ih h'

/-- If two ordinary ancestries from different seeds eagerly read
the same physical type, the type actually contains a registered
extra. No child-acceptance or third-vertex-birth hypothesis is used. -/
theorem ordinary_ancestries_shared_type_forces_extra
    (P : Presentation O C g os) (L : BirthLog m)
    (hP : ∀ i, pivotResource L i ∈ L.ordinary) (d k j : SeedTag L.seed) (hkj : k ≠ j)
    (hEnabled : ∀ T ∈ os, enabled L.seed T = true)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ L.host)
    {root₁ root₂ c₁ c₂ : C} {o₁ o₂ : O}
    (hs₁ : (P.data root₁).focus = {k.val}) (hs₂ : (P.data root₂).focus = {j.val})
    (hPath₁ : Relation.ReflTransGen (ordinaryCallStep P L) root₁ c₁)
    (hPath₂ : Relation.ReflTransGen (ordinaryCallStep P L) root₂ c₂)
    (ho₁ : o₁ ∈ P.catalog c₁) (ho₂ : o₂ ∈ P.catalog c₂) (hEq : P.kind o₁ = P.kind o₂) :
    ∃ q, q ∈ faceEdges (P.kind o₁) ∧ q ∈ L.extra := by
  have hCol₁ := ordinaryCallPath_preserves_colour P L hP d k hEnabled
    (hs₁.symm ▸ seed_colour_at_root L hP d k) hPath₁
  have hCol₂ := ordinaryCallPath_preserves_colour P L hP d j hEnabled
    (hs₂.symm ▸ seed_colour_at_root L hP d j) hPath₂
  have h₁ := P.sound c₁ o₁ ho₁
  have h₂ := P.sound c₂ o₂ ho₂
  obtain ⟨e,he,hE⟩ := h₁.2.2
  obtain ⟨f,hf,hF⟩ := h₂.2.2
  rw [← hEq] at hF
  have he' := hCol₁ e he
  have hf' := hCol₂ f hf
  exact differently_coloured_focus_reads_force_extra L hP d
    (mem_faceEdges.mpr hE) (mem_faceEdges.mpr hF) he'.1 hf'.1
    (fun h => hkj (he'.2.symm.trans (h.trans hf'.2))) (hHost _ h₁.1) (hEnabled _ h₁.1)

end
end JSP960.TrueFourCycle
