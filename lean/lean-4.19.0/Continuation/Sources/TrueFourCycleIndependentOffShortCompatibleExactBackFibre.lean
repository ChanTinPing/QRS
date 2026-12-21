module

public import TrueFourCycleIndependentOffShortBackWordDecorateInverse
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- This is the concrete compatible fibre in the 7faa51cd calculation.
Both sides contain the same k+1+a+b cutoff, and the actual enrolled
state determines the first-old-label test. -/
def offShortCompatibleBackFibreEquiv
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (s : OffFreshBackwardState G) (e : CutEdge G) (B J a b k : ℕ)
    (hLo : B≤k) (hHi : k+1+a+b≤J) :
    {D : List (OffNativeTrunkStep G T) // D.length=k ∧ offNativeTrunkChain hw s.1 D e ∧
      ∀ i,¬offFreshActualBadLabelAt s (D.map OffNativeTrunkStep.move) i} ≃
    {W // W∈(offShortTrueBackToRoot hw e k s).filter (fun W=>
      B≤W.length ∧ W.length+1+a+b≤J ∧ ∀ i,¬offFreshActualBadLabelAt s W i)} :=
  Equiv.ofBijective (fun D=>by
    refine ⟨D.val.map OffNativeTrunkStep.move,?_⟩
    have h := off_short_actual_compatible_decorated_mem hw s e D.val B J a b D.property.2.1
      (D.property.1.symm ▸ hLo) (D.property.1.symm ▸ hHi) D.property.2.2
    simpa only [D.property.1] using h) (by
      constructor
      · intro X Y he
        apply Subtype.ext
        have hEq := congrArg Subtype.val he
        have hD := (offShortDecoratedToMoves hw s.1 e k).injective
          (show offShortDecoratedToMoves hw s.1 e k ⟨X.val,X.property.1,X.property.2.1⟩ =
            offShortDecoratedToMoves hw s.1 e k ⟨Y.val,Y.property.1,Y.property.2.1⟩ from hEq)
        have hVal := congrArg Subtype.val hD
        exact hVal
      · intro W
        obtain ⟨hMem,_,_,hClean⟩ := Finset.mem_filter.mp W.property
        obtain ⟨D,hMap,_⟩ := off_short_true_back_to_root_decorates_uniquely hw e s k W.val hMem
        refine ⟨⟨D.val,D.property.1,D.property.2,?_⟩,Subtype.ext hMap⟩
        simpa only [hMap] using hClean)

end
end JSP960.TrueFourCycle
