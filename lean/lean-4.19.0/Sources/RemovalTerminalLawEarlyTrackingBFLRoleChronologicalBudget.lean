module

public import RemovalTerminalLawEarlyTrackingBFLRoleInheritedBudget
public import RemovalTerminalLawEarlyTrackingBFLRoleInteriorLedger
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity

set_option maxHeartbeats 1800000 in
theorem bflRole_inherited_chronological_quantitative
    (v s t : LadderState) (hv : LadderGood v) (hs : LadderGood s) (ht : LadderGood t)
    (w : List LadderLetter) (c : LadderLetter)
    (hrun : ladderRun v w=some s) (hc : ladderStep s c=some t)
    {N : ℕ} (a b : Fin N) (g : Graph) (T : Finset Offer) (ed : Edge) (he : ed∈v.edges)
    (dLo dHi cLo cHi B : ℕ) (hB : v.last+w.length+2≤B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi)
    (p η κ r η' : ℝ) (hp : 0≤p) (hη : 0≤η) (hη₁ : η≤1) (hr : 0≤r)
    (hη' : (2*((w++[c]).length:ℝ)*2^(w++[c]).length)*η≤η')
    (hη'' : (2*(w.length:ℝ)*2^w.length)*η≤η')
    (hLd : (1-η)*((N:ℝ)*p)≤((dLo-B:ℕ):ℝ))
    (hLc : (1-η)*((N:ℝ)*p^2)≤((cLo-B:ℕ):ℝ))
    (hUd : (dHi:ℝ)≤(1+η)*((N:ℝ)*p))
    (hUc : (cHi:ℝ)≤(1+η)*((N:ℝ)*p^2))
    (hK : ∀ e∈g,|((trackingWedges T g e).card:ℝ)-κ|≤r)
    (hA : (bflRootedCopies v hv.1 N a b g:ℝ)≤2*bflTemplateScale N p v) :
    let q := (N:ℝ)*p^c.edgeCount
    let X := (bflRootedCopies t ht.1 N a b g:ℝ)-q*(bflRootedCopies s hs.1 N a b g:ℝ)
    |(bflRoleNumerator t ht.1 N a b T g ed-q*bflRoleNumerator s hs.1 N a b T g ed)-κ*X|
      ≤ 5*r*η'*bflTemplateScale N p t := by
  let F := bflSuffixScale N p (w++[c])
  let F' := bflSuffixScale N p w
  let q := (N:ℝ)*p^c.edgeCount
  let D := bflBoxRadius η (w++[c]).length F
  let E := bflBoxRadius η w.length F'
  let A := (bflRootedCopies v hv.1 N a b g:ℝ)
  have hF : 0≤F := by unfold F bflSuffixScale; positivity
  have hF' : 0≤F' := by unfold F' bflSuffixScale; positivity
  have hq : 0≤q := by unfold q; positivity
  have hRun : ladderRun v (w++[c])=some t := by rw [ladderRun_append,hrun]; simp [ladderRun,hc]
  have hScale : bflTemplateScale N p v * F=bflTemplateScale N p t :=
    bflRole_chronological_scale_factor _ _ hv _ hRun _ _
  have hScale' : q*F'=F := (bflSuffixScale_snoc _ _ _ _).symm
  have hS : 0≤bflTemplateScale N p t := by unfold bflTemplateScale; positivity
  have hηp : 0≤η' := le_trans (by positivity) hη'
  have hD : D≤η'*F := (bflBoxRadius_linear η _ F hη hη₁ hF).trans
    (mul_le_mul_of_nonneg_right hη' hF)
  have hE : E≤η'*F' := (bflBoxRadius_linear η _ F' hη hη₁ hF').trans
    (mul_le_mul_of_nonneg_right hη'' hF')
  have h := bflRole_inherited_chronological_from_host v s t hv hs ht w c hrun hc a b g T ed he
    dLo dHi cLo cHi B hB H p η κ r hp hη hη₁ hLd hLc hUd hUc hK
  dsimp only at h ⊢
  rw [abs_of_nonneg hq] at h
  refine h.trans ?_
  have H' := bflRole_inherited_matched_box_budget A (bflTemplateScale N p v) F F'
    (bflTemplateScale N p t) 0 q r η' D E (Nat.cast_nonneg _) hF hF' hq hr hηp
    hA hScale hScale' hD hE (mul_nonneg hηp hS)
  change A*r*(D+q*E)≤_
  rw [show A*r*(D+q*E)=A*r*D+q*(A*r*E) by ring]
  simpa only [mul_zero,add_zero] using H'

end JSP960.RemovalTerminalLaw
