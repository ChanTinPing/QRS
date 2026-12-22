module

public import TrueFourCycleNativeMixedConeDistinctPositive
@[expose] public section

/-! Reindex the old portfolio by *charged named clock* rather
than by its caller's parent position. Old rows survive this
reindexing injectively. Together with the geometrically fresh
named rows they cover all but a bounded number of core marks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
noncomputable section
variable {L : ℕ} {R : Type*}

theorem repicked_old_named_and_fresh_cover_the_link
    (W old skip : Finset (Fin L)) (hOld : old⊆W) (hSkip : W\old⊆skip)
    (τ : Fin L→R) (mark : old→Fin L)
    (hMark : ∀ j,mark j∈W) (hKey : Function.Injective (τ∘mark)) :
    let oldPins := Finset.univ.image mark
    let newPins := Finset.univ\(W∪skip)
    oldPins⊆W ∧ Disjoint oldPins newPins ∧
    oldPins.card=old.card ∧
    (Finset.univ\(oldPins∪newPins)).card≤2*skip.card := by
  classical
  intro O N
  have hO : O⊆W := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact hMark j
  have hI : Function.Injective mark := fun _ _ he=>hKey (congrArg τ he)
  have hC : O.card=old.card := by
    rw [show O=Finset.univ.image mark from rfl,Finset.card_image_of_injective _ hI,Finset.card_univ]
    exact Fintype.card_coe _
  have hDis : Disjoint O N := by
    apply Finset.disjoint_left.mpr
    intro j h₁ h₂
    exact (Finset.mem_sdiff.mp h₂).2 (Finset.mem_union_left _ (hO h₁))
  have hGap : (W\O).card≤skip.card := by
    have h := Finset.card_le_card hSkip
    rw [Finset.card_sdiff_of_subset hOld] at h
    simpa only [Finset.card_sdiff_of_subset hO,hC] using h
  have hSub : Finset.univ\(O∪N)⊆(W\O)∪skip := by
    intro i hi
    obtain ⟨_,hOff⟩ := Finset.mem_sdiff.mp hi
    by_cases hW : i∈W
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hW,fun h=>hOff (Finset.mem_union_left _ h)⟩)
    · apply Finset.mem_union_right
      by_contra hS
      apply hOff
      apply Finset.mem_union_right
      apply Finset.mem_sdiff.mpr
      exact ⟨Finset.mem_univ _,fun h=>(Finset.mem_union.mp h).elim hW hS⟩
  refine ⟨hO,hDis,hC,(Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans ?_)⟩
  omega

end
end JSP960.TrueFourCycle
