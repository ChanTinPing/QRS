module

public import TrueFourCycleIndependentOffShortSoleAliasLocalForced
public import TrueFourCycleIndependentOffShortActualGraftFootprint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- The actual decoder supplies the backward chain and the equality of
painted supports. The two formal cardinal fields are the canonical
ones for the full and locally rerooted positive ancestry (cut k+1 and
cut 1, respectively). -/
theorem off_short_decoded_footprint_data {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ)
    (hSort : ∀ e : CutEdge G,e.val.1≤e.val.2)
    (e : CutEdge G) (P W V : DegreeGateWord)
    (hP : degreeGateAllowedWord T e.val none P)
    (hW : W≠[])
    (hAW : degreeGateAllowedWord T (degreeGateWordEnd e.val P) none W)
    (F U : Finset ℕ) (φ ψ : ℕ→ℕ)
    (hF : F.card=2+(P++W).length+((P++V).length-(P.length+1)))
    (hU : U.card=2+W.length+(V.length-1))
    (hpF : F.image φ=offNativePairFootprint e.val (P++W) (P++V))
    (hpU : U.image ψ=offNativePairFootprint (degreeGateWordEnd e.val P) W V) :
    ∃ D : OffShortNativeFootprintData G T, D.full=F ∧ D.local=U ∧
      D.fullPaint=φ ∧ D.localPaint=ψ ∧ D.back.length=P.length ∧
      D.start.1.val=degreeGateWordEnd e.val P ∧
      offFreshActualBackwardLegal hw D.start D.back := by
  obtain ⟨f,B,hf,hLen,hLeg,hRead⟩ :=
    off_short_native_graft_backward_footprint G T hw hSort e P W V hP hW hAW
  let s : OffFreshBackwardState G := (f,offNativePairFootprint f.val W V)
  have hFormal : F.card=U.card+B.length := by
    simp only [List.length_append] at hF
    omega
  have hLoc : U.image ψ=s.2 := by
    change U.image ψ=offNativePairFootprint f.val W V
    rwa [hf]
  have hFull : F.image φ = s.2∪(offNativeBackwardNewLabels s B).toFinset :=
    hpF.trans hRead
  exact ⟨⟨F,U,φ,ψ,B,s,hFormal,hLoc,hFull⟩,rfl,rfl,rfl,rfl,hLen,hf,hLeg⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
