module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldCrossDepth
public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRelaxedPivotKernel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- On every actually selected z, choose its native ordered
readback. Keep the entire data needed by the fixed-cell proof,
but no assumption about a different original k or starting root. -/
theorem off_short_fresh_actual_selected_readback
    (N d k a b L B : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hG : G.Sublist (physicalCompleteGraph N))
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offShortActualFreshSelected N d k a b L B G base shared) :
    let T := liveProposals (physicalCompleteOffers N) G
    ∃ (c : OffShortOldLocalReadback N a b G shared) (P : DegreeGateWord),
      P.length=k ∧ degreeGateAllowedWord T z.1 none P ∧
      degreeGateWordEnd z.1 P=c.f.val ∧
      z.2.1.1=P++c.leftWord ∧ z.2.1.2=P++c.rightWord := by
  intro T
  obtain ⟨P,x,s,t,y,L₀,R₀,hK,hWL,hWR,hL,hR,hYL,hYR,hxL,hxR,hAL,hBL,hAllowed,
    _,f,hOn,hF,j,_,hExitL,hExitR,q,hq,hLive,hLine⟩ :=
    off_short_actual_return_selected_live_wheel N d k a b L B G base shared hSort hG z (Or.inr hz)
  obtain ⟨hZ,hFlag⟩ : (∃ hZ : z∈degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G,
      decide ((z.2.1.1[k]?).map Prod.snd=(z.2.1.2[k]?).map Prod.snd)=shared) := by
    obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hz
    change v.val=z at he
    subst z
    exact ⟨v.property,(Finset.mem_filter.mp hv).2.2.2.2.2.2⟩
  have hBit := off_short_old_actual_raw_exit_bit P k hK
  rw [hWL,hWR,hFlag] at hBit
  have hExit : (P.leftStart=P.rightStart)↔s=t := by
    rw [hExitL,hExitR]
    constructor
    · intro h
      rcases edge_eq_iff.mp h with h|h
      · exact h.2
      · exact h.2.trans h.1
    · intro h; rw [h]
  have hPos : 0<a+b := by
    by_contra! h
    have hl : L₀=[] := List.length_eq_zero_iff.mp (by omega)
    have hr : R₀=[] := List.length_eq_zero_iff.mp (by omega)
    have hs : s=y := by simpa [hl] using hYL
    have ht : t=y := by simpa [hr] using hYR
    have hExitEq := hExit.mpr (hs.trans ht.symm)
    have hA : P.left=[] := List.length_eq_zero_iff.mp
      (by simpa [hl] using (off_short_alias_rim_trace_length x s L₀ P.left hL).symm)
    have hB : P.right=[] := List.length_eq_zero_iff.mp
      (by simpa [hr] using (off_short_alias_rim_trace_length x t R₀ P.right hR).symm)
    have hEq : z.2.1.1=z.2.1.2 := by
      rw [←hWL,←hWR]
      simp [OffShortRawParts.leftWord,OffShortRawParts.rightWord,hA,hB,hExitEq]
    obtain ⟨_,_,hX⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨⟨m,n⟩,hN,hE⟩ := Finset.mem_image.mp hX
    obtain ⟨_,hn,hty,_,_,_⟩ := Finset.mem_filter.mp hN
    exact hn (Prod.ext ((congrArg (fun t : DegreeGateHostMarkedObject=>t.2.1.1) hE).trans
      (hEq.trans (congrArg (fun t : DegreeGateHostMarkedObject=>t.2.1.2) hE).symm)) hty)
  let c : OffShortOldLocalReadback N a b G shared :=
    { x:=x, s:=s, t:=t, y:=y, L:=L₀, R:=R₀, aLen:=hAL, rLen:=hBL, positive:=hPos,
      left:=P.left, right:=P.right, traceL:=hL, traceR:=hR, endL:=hYL, endR:=hYR,
      σ:=P.terminal, f:=f, fOn:=hOn, q:=q, qBank:=hq, qLive:=hLive,
      line:=by
        cases shared with
        | false =>
          obtain ⟨hh,hf⟩ := hLine
          exact ⟨hh,hf,fun hs=>by simp [hExit.mpr hs] at hBit⟩
        | true =>
          obtain ⟨w,hh,hf⟩ := hLine
          exact ⟨w,hh,hf,hExit.mp (of_decide_eq_true hBit.symm)⟩ }
  refine ⟨c,P.earlier,hK,hAllowed,hF.symm,?_,?_⟩
  · simpa [OffShortOldLocalReadback.leftWord,c,OffShortRawParts.leftWord,hExitL,List.append_assoc] using hWL.symm
  · simpa [OffShortOldLocalReadback.rightWord,c,OffShortRawParts.rightWord,hExitR,List.append_assoc] using hWR.symm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
