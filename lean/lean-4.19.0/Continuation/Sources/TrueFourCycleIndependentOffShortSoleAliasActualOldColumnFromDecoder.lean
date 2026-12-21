module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldPrefixBackReadout
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- A wheel/pivot decoder has already fixed the ordered local
suffixes. Decorate each entry's own actual common prefix, and
store its one old label. Equal backward lists recover the same
forward prefix, so the native object is recovered, not just its
unordered support. -/
theorem off_short_old_decoded_same_wheel_actual_column
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (k M : ℕ) (h : ℝ) (hh : 0<h) (f : CutEdge G)
    (V₁ V₂ : DegreeGateWord) (x y : ℕ)
    (A : Finset DegreeGateHostMarkedObject)
    (hRoot : ∀ z∈A,z.1∈G.toFinset)
    (hWords : ∀ z∈A,∃ P : DegreeGateWord,
      P.length=k ∧ degreeGateAllowedWord T z.1 none P ∧
      degreeGateWordEnd z.1 P=f.val ∧ z.2.1.1=P++V₁ ∧ z.2.1.2=P++V₂)
    (hOld : ∀ (z : A),∃ t : ℕ,faceVerts z.val.2.2={x,y,t} ∧
      t∈offNativePairFootprint z.val.1 z.val.2.1.1 z.val.2.1.2)
    (hCap : ∀ z∈A,(offNativePairFootprint z.1 z.2.1.1 z.2.1.2).card≤M) :
    (A.card:ℝ)≤(M:ℝ)*(h^k*∑ e : CutEdge G,
      ((offShortTrueIncidenceMatrix G T hw h)^k) e f) := by
  classical
  let root (z : A) : CutEdge G := ⟨z.val.1,hRoot z z.property⟩
  let P (z : A) := Classical.choose (hWords z z.property)
  let U (z : A) := offNativePairFootprint z.val.1 z.val.2.1.1 z.val.2.1.2
  let s : OffFreshBackwardState G := (f,∅)
  have hRead (z : A) : ∃ W ∈ offShortTrueBackToRoot hw (root z) k s,
      offShortOldForwardFromBack f W=P z := by
    obtain ⟨hL,hA,hEnd,_,_⟩ := Classical.choose_spec (hWords z z.property)
    change (P z).length = k at hL
    simpa only [hL, s] using off_short_old_actual_prefix_back_readout hw (P z) (root z) f ∅ hA hEnd
  let back (z : A) := Classical.choose (hRead z)
  let tip (z : A) := Classical.choose (hOld z)
  let ix (z : A) : Fin ((U z).card) :=
    ((U z).orderIsoOfFin rfl).symm ⟨tip z,(Classical.choose_spec (hOld z)).2⟩
  let old (z : A) : Fin M := Fin.castLE (hCap z z.property) (ix z)
  apply off_short_old_same_wheel_pivot_card hw k M h hh s A root back old
    (fun z=>(Classical.choose_spec (hRead z)).1)
  intro a b hEq
  have he : root a=root b := congrArg Prod.fst hEq
  have hW : back a=back b := congrArg (fun q=>q.2.1) hEq
  have hOldIx : old a=old b := congrArg (fun q=>q.2.2) hEq
  have hP : P a=P b := ((Classical.choose_spec (hRead a)).2).symm.trans
    ((congrArg (offShortOldForwardFromBack f) hW).trans (Classical.choose_spec (hRead b)).2)
  have ha := Classical.choose_spec (hWords a a.property)
  have hb := Classical.choose_spec (hWords b b.property)
  have hRootEq : a.val.1=b.val.1 := congrArg (fun v : CutEdge G=>v.val) he
  have hLeft := ha.2.2.2.1.trans ((congrArg (fun p=>p++V₁) hP).trans hb.2.2.2.1.symm)
  have hRight := ha.2.2.2.2.trans ((congrArg (fun p=>p++V₂) hP).trans hb.2.2.2.2.symm)
  have hU : U a=U b := by unfold U; rw [hRootEq,hLeft,hRight]
  have hTip : tip a=tip b := by
    have hIx : (ix a).val=(ix b).val := congrArg (fun j : Fin M=>j.val) hOldIx
    have hFin : Fin.cast (congrArg Finset.card hU) (ix a)=ix b := Fin.ext hIx
    have hRank {U V : Finset ℕ} (hUV : U=V) (i : Fin U.card) (j : Fin V.card)
        (hij : Fin.cast (congrArg Finset.card hUV) i=j) :
        ((U.orderIsoOfFin rfl) i).val=((V.orderIsoOfFin rfl) j).val := by
      subst V
      have h : i=j := hij
      rw [h]
    have ht := hRank hU (ix a) (ix b) hFin
    simpa [ix] using ht
  have hFaceA : faceVerts a.val.2.2 = {x,y,tip a} := (Classical.choose_spec (hOld a)).1
  have hFaceB : faceVerts b.val.2.2 = {x,y,tip b} := (Classical.choose_spec (hOld b)).1
  have hType : a.val.2.2=b.val.2.2 := offer_eq_of_verts_eq (hFaceA.trans (hTip.symm ▸ hFaceB.symm))
  exact Subtype.ext (Prod.ext hRootEq (Prod.ext (Prod.ext hLeft hRight) hType))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
