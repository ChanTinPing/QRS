module

public import TrueFourCycleIndependentOffShortCleanBackwardNoParent
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

def OffNativeRawTrunkFibre (T : Finset Offer) (e f : Edge) (k : ℕ) :=
  {W : DegreeGateWord // W.length=k ∧ degreeGateAllowedWord T e none W ∧
    degreeGateWordEnd e W=f}

def OffNativeDecoratedTrunkFibre {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (e f : CutEdge G) (k : ℕ) :=
  {D : List (OffNativeTrunkStep G T) // D.length=k ∧ offNativeTrunkChain hw e D f ∧
    offNativeTrunkNoParent none D}

theorem off_native_decorated_raw_end {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (D : List (OffNativeTrunkStep G T)) :
    ∀ e f, offNativeTrunkChain hw e D f →
      degreeGateWordEnd e.val (D.map OffNativeTrunkStep.raw)=f.val := by
  induction D with
  | nil =>
    intro e f h
    exact congrArg Subtype.val h
  | cons a D ih =>
    intro e f h
    have hT := ih a.finish f h.2.2.2.2
    cases D with
    | nil =>
      simpa [degreeGateWordEnd,OffNativeTrunkStep.raw] using hT
    | cons b D =>
      have hLast := List.getLast?_eq_some_getLast
        (l := b.raw :: D.map OffNativeTrunkStep.raw) (List.cons_ne_nil _ _)
      simp only [degreeGateWordEnd,List.map_cons,List.getLast?_cons_cons,hLast,
        Option.map_some,Option.getD_some] at hT ⊢
      exact hT

def offNativeDecoratedTrunkRaw {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (e f : CutEdge G) (k : ℕ)
    (D : OffNativeDecoratedTrunkFibre hw e f k) :
    OffNativeRawTrunkFibre T e.val f.val k :=
  ⟨D.val.map OffNativeTrunkStep.raw, by simpa using D.property.1,
    (off_native_decorated_raw_allowed hw D.val e f none D.property.2.1).2 D.property.2.2,
    off_native_decorated_raw_end hw D.val e f D.property.2.1⟩

theorem off_native_decorated_trunk_raw_bijective {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (e f : CutEdge G) (k : ℕ) :
    Function.Bijective (offNativeDecoratedTrunkRaw hw e f k) := by
  constructor
  · intro D E h
    apply Subtype.ext
    exact off_native_decorated_raw_injective hw D.val E.val e f f
      D.property.2.1 E.property.2.1 (congrArg Subtype.val h)
  · intro W
    obtain ⟨D,g,hD,hRaw,he⟩ := off_native_actual_forward_decorate G T hw W.val e none W.property.2.1
    have hg : g=f := Subtype.ext (he.trans W.property.2.2)
    subst g
    have hLen : D.length=k := by
      simpa using (congrArg List.length hRaw).trans W.property.1
    have hPar : offNativeTrunkNoParent none D :=
      (off_native_decorated_raw_allowed hw D e f none hD).1 (hRaw.symm ▸ W.property.2.1)
    exact ⟨⟨D,hLen,hD,hPar⟩,Subtype.ext hRaw⟩

def offNativeDecoratedTrunkEquiv {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (e f : CutEdge G) (k : ℕ) :
    OffNativeDecoratedTrunkFibre hw e f k ≃ OffNativeRawTrunkFibre T e.val f.val k :=
  Equiv.ofBijective _ (off_native_decorated_trunk_raw_bijective hw e f k)

end
end JSP960.TrueFourCycle
