module

public import TrueFourCycleIndependentOffShortActualRelaxedPortPowerSum
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- The backwards word in the finite kernel canonically determines
every missing start resource. This is the inverse of the embedding
used for rejected paths, restricted to the exact prescribed endpoint. -/
def offShortDecorateBackwardWord {G : Graph} {T : Finset Offer} :
    OffFreshBackwardState G → List (OffFreshBackwardMove G T) →
      List (OffNativeTrunkStep G T)
  | _,[]=>[]
  | s,m::W=>⟨s.1,m.1,m.2⟩::offShortDecorateBackwardWord
      (offFreshShortBackwardEnroll s m) W

theorem off_short_decorate_backward_moves_eq
    {G : Graph} {T : Finset Offer} (W : List (OffFreshBackwardMove G T)) :
    ∀ s,(offShortDecorateBackwardWord s W).map OffNativeTrunkStep.move=W := by
  induction W with
  | nil => intro s; rfl
  | cons m W ih =>
    intro s
    cases m
    simp only [offShortDecorateBackwardWord,List.map_cons,OffNativeTrunkStep.move,ih]

theorem off_short_decorate_backward_native_chain
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (W : List (OffFreshBackwardMove G T)) :
    ∀ s e,offFreshActualBackwardLegal hw s W →
      (W.foldl offFreshShortBackwardEnroll s).1=e →
      offNativeTrunkChain hw s.1 (offShortDecorateBackwardWord s W) e := by
  induction W with
  | nil => intro s e _ h; exact h
  | cons m W ih =>
    intro s e hL hEnd
    exact ⟨rfl,hL.1,hL.2.1,Ne.symm hL.2.2.1,ih _ e hL.2.2.2 hEnd⟩

/-- Every relaxed finite roster entry admits the unique decorated
antecedent with the exact original root. -/
theorem off_short_true_back_to_root_decorates_uniquely
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (e : CutEdge G) (s : OffFreshBackwardState G)
    (k : ℕ) (W : List (OffFreshBackwardMove G T))
    (hW : W∈offShortTrueBackToRoot hw e k s) :
    ∃! D : {D : List (OffNativeTrunkStep G T) //
      D.length=k ∧ offNativeTrunkChain hw s.1 D e},
      D.val.map OffNativeTrunkStep.move=W := by
  obtain ⟨hLen,hL,hEnd⟩ := off_short_true_back_to_root_legal hw e k s W hW
  let D := offShortDecorateBackwardWord s W
  have hMap : D.map OffNativeTrunkStep.move=W := off_short_decorate_backward_moves_eq W s
  have hLen' : D.length=k := by simpa [hLen] using congrArg List.length hMap
  let x : {D : List (OffNativeTrunkStep G T) // D.length=k ∧ offNativeTrunkChain hw s.1 D e} :=
    ⟨D,hLen',off_short_decorate_backward_native_chain hw W s e hL hEnd⟩
  refine ⟨x,hMap,?_⟩
  intro y hy
  exact (offShortDecoratedToMoves hw s.1 e k).injective (hy.trans hMap.symm)

end
end JSP960.TrueFourCycle
