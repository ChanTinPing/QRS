module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldBackInjection
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Read the genuine forward prefix from its actual backwards moves.
The entry edge in the backwards direction is the exit edge of the
same literal marked offer in the forward direction. -/
def offShortOldForwardFromBack {G : Graph} {T : Finset Offer} :
    CutEdge G → List (OffFreshBackwardMove G T) → DegreeGateWord
  | _,[] => []
  | f,m::W => offShortOldForwardFromBack m.2 W++[(m.1.val,f.val)]

theorem off_short_old_back_recovers_forward
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (D : List (OffNativeTrunkStep G T)) :
    ∀ (f e : CutEdge G),offNativeTrunkChain hw f D e →
      offShortOldForwardFromBack f (D.map OffNativeTrunkStep.move)=
        (D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw := by
  induction D with
  | nil => intro f e _; rfl
  | cons m D ih =>
    intro f e h
    have hStart : m.start=f := h.1
    have hTail : offNativeTrunkChain hw m.finish D e := h.2.2.2.2
    simp only [List.map_cons,offShortOldForwardFromBack,List.reverse_cons,List.map_append,
      List.map_nil,OffNativeTrunkStep.move]
    rw [ih m.finish e hTail]
    simp [OffNativeTrunkStep.raw,OffNativeTrunkStep.flip,hStart]

/-- The true accepted word already supplies a member of the exact
backward list, with its literal raw prefix remembered on readback.
No clean label premise is needed for this membership. -/
theorem off_short_old_actual_prefix_back_readout
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (P : DegreeGateWord) (e f : CutEdge G) (U : Finset ℕ)
    (hP : degreeGateAllowedWord T e.val none P)
    (hf : degreeGateWordEnd e.val P=f.val) :
    ∃ W∈offShortTrueBackToRoot hw e P.length (f,U),
      offShortOldForwardFromBack f W=P := by
  obtain ⟨D,g,hChain,hRaw,hEnd⟩ := off_native_actual_forward_decorate G T hw P e none hP
  have hgf : g=f := Subtype.ext (hEnd.trans hf)
  subst g
  let R := D.reverse.map OffNativeTrunkStep.flip
  let W := R.map OffNativeTrunkStep.move
  have hR : offNativeTrunkChain hw f R e := off_native_trunk_chain_reverse hw D e f hChain
  have hLength : W.length=P.length := by
    have hLen := congrArg List.length hRaw
    simpa [W,R] using hLen
  have hMem := off_short_true_back_to_root_mem hw e W (f,U)
    (off_native_decorated_moves_legal hw R (f,U) e hR)
    (off_short_decorated_moves_endpoint hw R (f,U) e hR)
  refine ⟨W,hLength ▸ hMem,?_⟩
  rw [off_short_old_back_recovers_forward hw R f e hR]
  simpa [R,List.map_reverse,List.map_map,Function.comp_def,OffNativeTrunkStep.flip] using hRaw

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
