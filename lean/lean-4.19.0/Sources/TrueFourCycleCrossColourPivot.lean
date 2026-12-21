module

public import TrueFourCycleMarkedPathEnrolled
public import TrueFourCycleOrdinaryColourPaths
@[expose] public section

/-! Crossing colours is an actual marked event: two distinct roots
cannot produce the same nonzero pivotal coordinate using only their
ordinary entered histories. The failing charge is an encountered
physical extra, not a placeholder at the logical pivot address. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

variable {m : ℕ} {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

theorem ordinary_pairedPivot_target_has_seed_colour
    (P : Presentation O C g os) (L : BirthLog m)
    (hBorn : ∀ i, pivotResource L i ∈ L.ordinary) (d q : SeedTag L.seed)
    (hEnabled : ∀ T ∈ os, enabled L.seed T = true)
    (target : Offer) {depth : ℕ} {left right : O → V} {t : V} {c : C} {path : List O}
    (hCol : focusHasSeedColour L hBorn d q (P.data c).focus)
    (hP : PairedPivotPath (P.catalog ∘ P.next) P.kind target depth left right t (P.catalog c) path)
    (hAll : ∀ o ∈ path, faceEdges (P.kind o) ⊆ L.ordinary) :
    ∃ s : SeedTag L.seed, s = q ∧ ∀ e ∈ faceEdges target,
      edgeColour (BirthLog.ordinaryOnly L hBorn) (ordinaryOnly_extra_empty L hBorn) d e = s := by
  induction depth generalizing left right t c path with
  | zero => cases hP
  | succ k ih =>
    cases path with
    | nil => cases hP
    | cons o ps =>
      rcases hP with ⟨ho,_,_,_,_,_,hEnd⟩
      have hs := P.sound c o ho
      have hoOrd := hAll o (by simp)
      rcases hEnd with ⟨hEq,_⟩ | ⟨_,_,_,hMore⟩
      · obtain ⟨e,he,hE⟩ := hs.2.2
        have had : L.asEnrollment.admitted (P.kind o) :=
          ⟨hoOrd.trans Finset.subset_union_left,hEnabled _ hs.1⟩
        have hB : L.asEnrollment.birthFace (P.kind o) := by
          by_contra hn
          obtain ⟨f,hf,hX⟩ := exceptional_has_extra had hn
          exact Finset.disjoint_left.mp Finset.disjoint_sdiff (hoOrd hf) hX
        obtain ⟨s,hS⟩ := birth_face_is_monochrome L hBorn d hB
        have hsQ : s = q := (hS e (mem_faceEdges.mpr hE)).symm.trans (hCol e he).2
        exact ⟨s,hsQ,by rw [← hEq]; exact hS⟩
      · have hCol' := ordinaryCallStep_preserves_colour P L hBorn d q hEnabled hCol
          (show ordinaryCallStep P L c (P.next o) from ⟨o,ho,hoOrd,rfl⟩)
        exact ih hCol' hMore (fun p hp => hAll p (List.mem_cons_of_mem _ hp))

/-- Both active paths use real offered types. At least one entails a
registered extra support edge when their genuine root seeds differ. -/
theorem distinct_seed_pairedPivots_force_registered_extra
    (P : Presentation O C g os) (L : BirthLog m)
    (hBorn : ∀ i, pivotResource L i ∈ L.ordinary) (d q₁ q₂ : SeedTag L.seed)
    (hDiff : q₁ ≠ q₂) (hEnabled : ∀ T ∈ os, enabled L.seed T = true)
    (target : Offer) {k₁ k₂ : ℕ} {l₁ r₁ l₂ r₂ : O → V} {t₁ t₂ : V}
    {c₁ c₂ : C} {p₁ p₂ : List O}
    (hRoot₁ : (P.data c₁).focus = {q₁.val}) (hRoot₂ : (P.data c₂).focus = {q₂.val})
    (hP₁ : PairedPivotPath (P.catalog ∘ P.next) P.kind target k₁ l₁ r₁ t₁ (P.catalog c₁) p₁)
    (hP₂ : PairedPivotPath (P.catalog ∘ P.next) P.kind target k₂ l₂ r₂ t₂ (P.catalog c₂) p₂)
    (hAd : ∀ o ∈ p₁ ++ p₂, L.asEnrollment.admitted (P.kind o)) :
    ∃ o ∈ p₁ ++ p₂, ∃ f ∈ faceEdges (P.kind o), f ∈ L.extra := by
  by_contra! hN
  have hAll (o : O) (ho : o ∈ p₁ ++ p₂) : faceEdges (P.kind o) ⊆ L.ordinary := by
    intro f hf
    exact (Finset.mem_union.mp ((hAd o ho).1 hf)).resolve_right (hN o ho f hf)
  have hC₁ := hRoot₁.symm ▸ seed_colour_at_root L hBorn d q₁
  have hC₂ := hRoot₂.symm ▸ seed_colour_at_root L hBorn d q₂
  obtain ⟨s,hs,hS⟩ := ordinary_pairedPivot_target_has_seed_colour P L hBorn d q₁ hEnabled
    target hC₁ hP₁ (fun o ho => hAll o (List.mem_append_left _ ho))
  obtain ⟨q,hq,hQ⟩ := ordinary_pairedPivot_target_has_seed_colour P L hBorn d q₂ hEnabled
    target hC₂ hP₂ (fun o ho => hAll o (List.mem_append_right _ ho))
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (by rw [faceEdges_card]; decide : 0 < (faceEdges target).card)
  exact hDiff (hs.symm.trans (((hS f hf).symm.trans (hQ f hf)).trans hq))

end
end JSP960.TrueFourCycle

