module

public import TrueFourCycleIndependentOffFreshPaidAtlasReadsSimple
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- The constructor of the fixed-root, fixed-port cell uses both
literal raw arm words and the chosen original terminal offer.
No physical equality is imposed on independent cone coordinates. -/
def offFreshNativePathTipEncode (e : Edge) (P Q : DegreeGateWord)
    (a x y : ℕ) (base : Offer) (L R : List ℕ) (τ : Offer) : DegreeGateHostMarkedObject :=
  (e,(P++offFreshReverseWord a (offFreshTotalFace a base) x L,
    Q++offFreshReverseWord a (offFreshTotalFace a base) y R),τ)

theorem off_fresh_native_path_tip_encode_inj
    (G : Graph) (T : Finset Offer) (complete : ∀ τ,Eligible G τ → τ∈T)
    (e : Edge) (P Q : DegreeGateWord) (a x y : ℕ) (base : Offer)
    (L R L' R' : List ℕ) (τ τ' : Offer)
    (hL : offFreshReverseLegal G a (offFreshTotalFace a base) x (degreeGateWordLast none P) L)
    (hR : offFreshReverseLegal G a (offFreshTotalFace a base) y (degreeGateWordLast none Q) R)
    (hL' : offFreshReverseLegal G a (offFreshTotalFace a base) x (degreeGateWordLast none P) L')
    (hR' : offFreshReverseLegal G a (offFreshTotalFace a base) y (degreeGateWordLast none Q) R')
    (hEq : offFreshNativePathTipEncode e P Q a x y base L R τ =
      offFreshNativePathTipEncode e P Q a x y base L' R' τ') :
    L=L' ∧ R=R' ∧ τ=τ' := by
  have hLP : P++offFreshReverseWord a (offFreshTotalFace a base) x L =
      P++offFreshReverseWord a (offFreshTotalFace a base) x L' :=
    congrArg (fun z : DegreeGateHostMarkedObject => z.2.1.1) hEq
  have hRQ : Q++offFreshReverseWord a (offFreshTotalFace a base) y R =
      Q++offFreshReverseWord a (offFreshTotalFace a base) y R' :=
    congrArg (fun z : DegreeGateHostMarkedObject => z.2.1.2) hEq
  have hLeft := List.append_cancel_left hLP
  have hRight := List.append_cancel_left hRQ
  have hVL := (off_fresh_reverse_actual_arm G T complete a base x
    (degreeGateWordLast none P) L hL).2
  have hVR := (off_fresh_reverse_actual_arm G T complete a base y
    (degreeGateWordLast none Q) R hR).2
  have hWL := (off_fresh_reverse_actual_arm G T complete a base x
    (degreeGateWordLast none P) L' hL').2
  have hWR := (off_fresh_reverse_actual_arm G T complete a base y
    (degreeGateWordLast none Q) R' hR').2
  have hEqL : L.map (fun y=>(y,true))=L'.map (fun y=>(y,true)) :=
    hVL.symm.trans ((congrArg (degreeGateOrientedWords (a,x)) hLeft).trans hWL)
  have hEqR : R.map (fun x=>(x,true))=R'.map (fun x=>(x,true)) :=
    hVR.symm.trans ((congrArg (degreeGateOrientedWords (a,y)) hRight).trans hWR)
  exact ⟨by simpa [List.map_map,Function.comp_def] using congrArg (List.map Prod.fst) hEqL,
    by simpa [List.map_map,Function.comp_def] using congrArg (List.map Prod.fst) hEqR,
    congrArg (fun z : DegreeGateHostMarkedObject => z.2.2) hEq⟩

#print axioms off_fresh_native_path_tip_encode_inj
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
