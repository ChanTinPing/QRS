module

public import RemovalTerminalLawEarlyTrackingBFLRoleTerminalInitial
public import RemovalTerminalLawEarlyTrackingBFLRoleInitialScale
public import RemovalTerminalLawEarlyTrackingBFLRoleStateRatios
public import RemovalTerminalLawEarlyTrackingBFLRoleChildBudget
public import RemovalTerminalLawEarlyTrackingBFLRoleFanPhysical
public import RemovalTerminalLawEarlyTrackingBFLRoleBoxBudget
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookJointSurvival BookPrivateCavity

set_option maxHeartbeats 2800000 in
theorem bflRole_initial_far_before_exit
    {N M : ℕ} (hM : 3≤M) (p ζ : ℕ→ℝ) (z : TrackingState)
    (a b : Fin N) (hab : a≠b) (T : Finset Offer)
    (hT : ∀ u,u∈T ↔ faceVerts u⊆Finset.range N) (hg : ∀ e∈z.graph,e.1<e.2)
    (v : LadderState) (hv : LadderGood v) (w : List LadderLetter)
    (hw : ladderRun emptyLadder w=some v)
    (hW : BFLBoundedWord M (w++[.escape,.one]))
    (dLo dHi cLo cHi J : ℕ) (hJ : v.last+3≤J)
    (H : BFLForwardHostBounds (N:=N) z.graph dLo dHi cLo cHi)
    (κ r η σ : ℝ)
    (hp : 0<p z.index) (hζ : 0<ζ z.index) (hη : 0≤η) (hη' : η≤1) (hr : 0≤r)
    (hκ : 0≤κ)
    (hLd : (1-η)*((N:ℝ)*p z.index)≤((dLo-J:ℕ):ℝ))
    (hLc : (1-η)*((N:ℝ)*(p z.index)^2)≤((cLo-J:ℕ):ℝ))
    (hUd : (dHi:ℝ)≤(1+η)*((N:ℝ)*p z.index))
    (hUc : (cHi:ℝ)≤(1+η)*((N:ℝ)*(p z.index)^2))
    (hK : ∀ e∈z.graph,|((trackingWedges T z.graph e).card:ℝ)-κ|≤r)
    (hWidth : ζ z.index*((w++[LadderLetter.escape]).length:ℝ)*(3:ℝ)^(3*M)≤1/512)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M p ζ j z<1)
    (hSign : 0≤σ*((bflRootedCopies (bflRole_initialSeed v) (bflRole_initialSeed_good v hv).1 N a b z.graph:ℝ)-
      ((N:ℝ)*(p z.index)^2)*(bflRootedCopies (regularRoleProxy v) (regularRoleProxy_good v hv).1 N a b z.graph:ℝ))) :
    let U := bflRole_initialSeed v
    let hU := bflRole_initialSeed_good v hv
    let W := (bflRootedCopies U hU.1 N a b z.graph:ℝ)
    let S := bflTemplateScale N (p z.index) U
    let B := bflSignedWeight M (w++[LadderLetter.escape,.one]).length
      (escapeCount (w++[LadderLetter.escape,.one]))*ζ z.index*S
    let q := (N:ℝ)*(p z.index)^2
    ∃ F : ℝ,|bflRoleNumerator U hU.1 N a b T z.graph (v.last,v.last+2)-κ*W-F|
      ≤8*r*η*S+((v.last+2:ℝ)+|κ-q|)*W ∧
      -(1+(1/64:ℝ))*κ*B/3≤σ*F := by
  let P := regularRoleProxy v
  let U := bflRole_initialSeed v
  let q := (N:ℝ)*(p z.index)^2
  let S := bflTemplateScale N (p z.index) U
  let S₀ := bflTemplateScale N (p z.index) P
  let F₀ := bflSuffixScale N (p z.index) [.one]
  let W := (bflRootedCopies U (bflRole_initialSeed_good v hv).1 N a b z.graph:ℝ)
  let V := (bflRootedCopies P (regularRoleProxy_good v hv).1 N a b z.graph:ℝ)
  let X := W-q*V
  have hWP : BFLBoundedWord M (w++[.escape]) :=
    BFLBoundedWord_prefix M hM _ [.one] (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hW)
  have hrP : ladderRun emptyLadder (w++[.escape])=some P :=
    (bflRole_regular_proxies_run w v hw).1
  have HY := bflRole_actual_count_ratios_before_exit hM p ζ z a b hab _ hWP hp hζ hWidth hGood
  simp only [bflPhysicalWordCount,bflPhysicalWordScale,bflWordState_of_actual _ _ hrP] at HY
  change 0<V ∧ V≤(257/256:ℝ)*S₀ ∧ _ at HY
  have hne : (ladderLiveRoster P (regularRoleProxy_good v hv).1 N a b z.graph).Nonempty := by
    apply Finset.card_pos.mp
    have h : (0:ℝ)<((ladderLiveRoster P (regularRoleProxy_good v hv).1 N a b z.graph).card:ℝ) := HY.1
    exact_mod_cast h
  have hG := bflRole_terminal_initial_from_host v hv a b z.graph T hT hg dLo dHi cLo cHi J hJ H
    (p z.index) η κ r q hp.le hη hη' hr hLd hLc hUd hUc hK hne
  dsimp only at hG
  have hF₀ : 0≤F₀ := by unfold F₀ bflSuffixScale; positivity
  have hS₀ : 0≤S₀ := by unfold S₀ bflTemplateScale; positivity
  have hV : V≤2*S₀ := by linarith only [HY.2.1,hS₀]
  have hScale : S₀*F₀=S := bflRole_initial_proxy_scale v U hv [] rfl _ _
  have hδ : bflBoxRadius η 1 F₀≤4*η*F₀ := by
    have HH := bflBoxRadius_linear η 1 F₀ hη hη' hF₀
    norm_num at HH
    exact HH
  have hR : V*r*bflBoxRadius η 1 F₀≤8*r*η*S := by
    calc
      _ ≤ V*r*(4*η*F₀) := mul_le_mul_of_nonneg_left hδ (by positivity : 0≤V*r)
      _ ≤ 2*S₀*r*(4*η*F₀) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hV hr) (by positivity)
      _ = _ := by rw [←hScale]; ring
  refine ⟨(W/V)*X,?_,?_⟩
  · refine hG.trans ?_
    change V*r*bflBoxRadius η 1 F₀+((P.last:ℝ)+1)*W+W*|κ-q|
      ≤8*r*η*S+((v.last+2:ℝ)+|κ-q|)*W
    have hPL : (P.last:ℝ)+1=(v.last+2:ℝ) := by
      simp [P,regularRoleProxy,ladderAppend]
      ring
    rw [hPL]
    calc
      _ ≤ 8*r*η*S+((v.last+2:ℝ)*W)+W*|κ-q| :=
        add_le_add_left (add_le_add_left hR _) _
      _ = _ := by ring
  · apply le_trans _ (bflRole_same_variable_feedback_favorable
      W V X σ 0 (Nat.cast_nonneg _) HY.1 hSign le_rfl)
    change -(1+(1/64:ℝ))*κ*(bflSignedWeight M _ _*ζ z.index*S)/3≤-0
    rw [neg_zero]
    have hBeta : 0≤κ*(bflSignedWeight M (w++[LadderLetter.escape,.one]).length
      (escapeCount (w++[LadderLetter.escape,.one]))*ζ z.index*S) := by
      unfold S bflTemplateScale bflSignedWeight
      positivity
    linarith only [hBeta]

end JSP960.RemovalTerminalLaw
