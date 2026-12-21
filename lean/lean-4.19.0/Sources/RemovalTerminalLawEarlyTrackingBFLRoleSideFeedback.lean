module

public import RemovalTerminalLawEarlyTrackingBFLRoleSideTerminalBudget
public import RemovalTerminalLawEarlyTrackingBFLRoleStateRatios
public import RemovalTerminalLawEarlyTrackingBFLRoleChildBudget
public import RemovalTerminalLawEarlyTrackingBFLRoleActualChildShape
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity BookJointSurvival

set_option maxHeartbeats 2300000 in
theorem bflRole_side_terminal_before_exit
    {N M : ℕ} (hM : 3≤M) (p ζ : ℕ→ℝ) (z : TrackingState)
    (P U : LadderState) (hP : LadderGood P) (hU : LadderGood U)
    (I : Finset ℕ) (σ : ℕ→ℕ) (G : BFLSideRoleGeometry P U I σ)
    (a b : Fin N) (hab : a≠b) (T : Finset Offer) (ed : ℕ)
    (he : (ed,P.last)∈P.edges) (he' : ed+1=P.last)
    (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N) (hg : ∀ e∈z.graph,e.1<e.2)
    (w v : List LadderLetter) (hW : BFLBoundedWord M w) (hV : BFLBoundedWord M v)
    (hC : BFLBoundedWord M (v++[LadderLetter.one]))
    (hw : ladderRun emptyLadder w=some U) (hv : ladderRun emptyLadder v=some P)
    (hWidth : ∀ l∈({w,v}:Finset (List LadderLetter)),
      ζ z.index*(l.length:ℝ)*(3:ℝ)^(3*M)≤1/512)
    (hWeight : 3*bflSignedWeight M (v++[LadderLetter.one]).length (escapeCount (v++[LadderLetter.one]))=
      bflSignedWeight M w.length (escapeCount w))
    (κ r η F sign : ℝ) (hsign : |sign|=1)
    (hp : 0<p z.index) (hζ : 0<ζ z.index) (hr : 0≤r) (hη : 0≤η) (hF : 0≤F)
    (hκ : (N:ℝ)*(p z.index)^2≤(257/256:ℝ)*κ)
    (hSc : bflTemplateScale N (p z.index) P*F=bflTemplateScale N (p z.index) U)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M p ζ j z<1)
    (hX : ∀ e∈z.graph,|((trackingWedges T z.graph e).card:ℝ)-κ|≤r)
    (hY : ∀ f∈ladderLiveRoster P hP.1 N a b z.graph,
      |((fullSideLadderRoster U hU I (sideRoleChooseRoot P σ f) z.graph).card:ℝ)-F|≤η*F) :
    let W := (bflRootedCopies U hU.1 N a b z.graph:ℝ)
    let B := bflSignedWeight M w.length (escapeCount w)*ζ z.index*bflTemplateScale N (p z.index) U
    let q := (N:ℝ)*(p z.index)^2
    ∃ L : ℝ,|bflRoleNumerator U hU.1 N a b T z.graph (σ ed,σ P.last)-κ*W-L|≤
      2*r*η*bflTemplateScale N (p z.index) U+((P.last+1:ℝ)+|κ-q|)*W ∧
      -(1+(1/64:ℝ))*κ*B/3≤sign*L := by
  classical
  let W := (bflRootedCopies U hU.1 N a b z.graph:ℝ)
  let V := (bflRootedCopies P hP.1 N a b z.graph:ℝ)
  let q := (N:ℝ)*(p z.index)^2
  let S := bflTemplateScale N (p z.index) U
  let S₀ := bflTemplateScale N (p z.index) P
  let A := (bflRootedCopies (ladderAppend P (some ed))
    (by have H:=hP.1; change 1≤P.last+1; omega) N a b z.graph:ℝ)
  let X := A-q*V
  let ω := bflSignedWeight M w.length (escapeCount w)
  let ω' := bflSignedWeight M (v++[LadderLetter.one]).length (escapeCount (v++[LadderLetter.one]))
  have hCount (l : List LadderLetter) (s : LadderState) (hs : LadderGood s)
      (hL : BFLBoundedWord M l) (hRun : ladderRun emptyLadder l=some s)
      (hBound : ζ z.index*(l.length:ℝ)*(3:ℝ)^(3*M)≤1/512) :
      0<(bflRootedCopies s hs.1 N a b z.graph:ℝ) ∧
      (bflRootedCopies s hs.1 N a b z.graph:ℝ)≤(257/256:ℝ)*bflTemplateScale N (p z.index) s ∧
      bflTemplateScale N (p z.index) s≤(257/256:ℝ)*(bflRootedCopies s hs.1 N a b z.graph:ℝ) := by
    have H := bflRole_actual_count_ratios_before_exit hM p ζ z a b hab l hL hp hζ hBound hGood
    simpa only [bflPhysicalWordCount,bflPhysicalWordScale,bflWordState_of_actual _ _ hRun] using H
  have hW' := hCount w U hU hW hw (hWidth w (by simp))
  have hV' := hCount v P hP hV hv (hWidth v (by simp))
  change 0<W ∧ W≤(257/256:ℝ)*S ∧ S≤(257/256:ℝ)*W at hW'
  change 0<V ∧ V≤(257/256:ℝ)*S₀ ∧ S₀≤(257/256:ℝ)*V at hV'
  have hn : (ladderLiveRoster P hP.1 N a b z.graph).Nonempty := by
    apply Finset.card_pos.mp
    have H : (0:ℝ)<((ladderLiveRoster P hP.1 N a b z.graph).card:ℝ) := hV'.1
    exact_mod_cast H
  have hS : 0≤S := by unfold S bflTemplateScale; positivity
  have hq : 0<q := by
    have hN : 0<(N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
    unfold q
    positivity
  have hκ' : 0<κ := by
    linarith only [hκ,show 0<(N:ℝ)*(p z.index)^2 from hq]
  have hV₂ : V≤2*S₀ := by
    have hS₀ : 0≤S₀ := by unfold S₀ bflTemplateScale; positivity
    linarith only [hV'.2.1,hS₀]
  have hStep := bflRole_actual_one_face_step P ed he'
  have hA := (ladderStep_good_count _ _ _ hP hStep).1
  have hX' := bflRole_actual_child_under_strips hM p ζ z a b hab v .one P (ladderAppend P (some ed))
    hP hA hC hv hStep hp hζ hGood
  simp only [LadderLetter.edgeCount] at hX'
  change |X|≤ω'*ζ z.index*q*S₀ at hX'
  have H := bflRole_terminal_side_quantitative P U hP hU I σ G a b T z.graph ed he hT hg
    (p z.index) κ r η F q hr hη hF hV₂ hSc hn hX hY
  refine ⟨(W/V)*X,H,?_⟩
  exact bflRole_child_signed_budget X W V S S₀ (ζ z.index) κ q ω ω' sign
    hW'.1.le hV'.1 hS hζ.le hκ'.le hq.le (by unfold ω' bflSignedWeight; positivity)
    hsign hWeight hW'.2.1 hV'.2.2 hκ hX'

end JSP960.RemovalTerminalLaw
