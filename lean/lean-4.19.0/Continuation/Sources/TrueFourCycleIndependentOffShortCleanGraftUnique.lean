module

public import TrueFourCycleIndependentOffShortCleanRelaxedOriginalInverse
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- A clean backward graft is uniquely decoded from the two original
marked words and the common-depth index. This includes two different
ports ending at the same pivot/face. -/
theorem off_short_relaxed_graft_unique
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (e f g : CutEdge G) (B C : List (OffNativeTrunkStep G T))
    (hB : offNativeTrunkChain hw f B e)
    (hC : offNativeTrunkChain hw g C e)
    (p q : OffShortLocalPort)
    (hLen : B.length=C.length)
    (hL : (offShortPortGraft p ((B.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw)).leftWord =
      (offShortPortGraft q ((C.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw)).leftWord)
    (hR : (offShortPortGraft p ((B.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw)).rightWord =
      (offShortPortGraft q ((C.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw)).rightWord) :
    p=q ∧ B=C := by
  let B' := B.reverse.map OffNativeTrunkStep.flip
  let C' := C.reverse.map OffNativeTrunkStep.flip
  let D := offShortPortGraft p (B'.map OffNativeTrunkStep.raw)
  let E := offShortPortGraft q (C'.map OffNativeTrunkStep.raw)
  have hEq : D=E := off_short_native_raw_parts_unique D E
    (by simpa [D,E,B',C',offShortPortGraft] using hLen) hL hR
  have hPort : p=q := by
    have h := congrArg offShortPort hEq
    simpa only [D,E,off_short_port_graft] using h
  have hRaw : B'.map OffNativeTrunkStep.raw=C'.map OffNativeTrunkStep.raw :=
    congrArg OffShortRawParts.earlier hEq
  have hRev : B'=C' := off_native_decorated_raw_injective hw B' C' e f g
    (off_native_trunk_chain_reverse hw B f e hB)
    (off_native_trunk_chain_reverse hw C g e hC) hRaw
  have hBack := congrArg (fun W : List (OffNativeTrunkStep G T)=>
    W.reverse.map OffNativeTrunkStep.flip) hRev
  exact ⟨hPort,by simpa only [B',C',off_native_trunk_reverse_involution] using hBack⟩

end
end JSP960.TrueFourCycle
