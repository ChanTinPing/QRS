module

public import RemovalTerminalLawEarlyTrackingBFLRoleActualChildShape
public import RemovalTerminalLawEarlyTrackingBFLRoleTerminalRecenter
public import RemovalTerminalLawEarlyTrackingBFLRoleWeights
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookJointSurvival

set_option maxHeartbeats 1700000 in
theorem bflRole_ordinary_terminal_before_exit
    {N M : ℕ} (hM : 3≤M) (p ζ : ℕ→ℝ) (z : TrackingState)
    (a b : Fin N) (hab : a≠b) (T : Finset Offer)
    (hT : ∀ u,u∈T ↔ faceVerts u⊆Finset.range N) (hg : ∀ e∈z.graph,e.1<e.2)
    (w : List LadderLetter) (c : LadderLetter) (hE : c.edgeCount=2)
    (hW : BFLBoundedWord M (w++[c])) (hc' : c≠.escape)
    (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hr : ladderRun emptyLadder w=some s) (hc : ladderStep s c=some t)
    (x : ℕ) (he : (x,s.last)∈s.edges) (hchild : t=ladderAppend s (some x))
    (κ σ : ℝ) (hσ : |σ|=1) (hp : 0<p z.index) (hζ : 0<ζ z.index)
    (hκ : (N:ℝ)*(p z.index)^2≤(1+(1/64:ℝ))*κ)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M p ζ j z<1) :
    let W := (bflRootedCopies s hs.1 N a b z.graph:ℝ)
    let q := (N:ℝ)*(p z.index)^2
    let S := bflTemplateScale N (p z.index) s
    let B := bflSignedWeight M w.length (escapeCount w)*ζ z.index*S
    ∃ F : ℝ,|bflRoleNumerator s hs.1 N a b T z.graph (x,s.last)-κ*W-F|
      ≤ ((s.last+1:ℝ)+|κ-q|)*W ∧ -(1+(1/64:ℝ))*κ*B/3≤σ*F := by
  let W := (bflRootedCopies s hs.1 N a b z.graph:ℝ)
  let q := (N:ℝ)*(p z.index)^2
  let F := (bflRootedCopies t ht.1 N a b z.graph:ℝ)-q*W
  let S := bflTemplateScale N (p z.index) s
  let ω := bflSignedWeight M w.length (escapeCount w)
  let ω' := bflSignedWeight M (w++[c]).length (escapeCount (w++[c]))
  have hN : 0<(N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have hS : 0<S := bflTemplateScale_pos _ _ hN hp _
  have hω' : 0<ω' := by unfold ω' bflSignedWeight; positivity
  have H := bflRole_actual_child_under_strips hM p ζ z a b hab w c s t hs ht hW hr hc hp hζ hGood
  dsimp only at H
  rw [hE] at H
  change |F|≤ω'*ζ z.index*q*S at H
  have hn : |σ*F|=|F| := by rw [abs_mul,hσ,one_mul]
  have hC : escapeCount (w++[c])=escapeCount w := by
    rw [escapeCount_append]
    cases c <;> simp_all [escapeCount]
  have hLen : (w++[c]).length=w.length+1 := by simp
  have hW' : 3*ω'=ω := by
    unfold ω' ω
    rw [hC,hLen]
    apply bflSignedWeight_extend
    rcases hW.2.2 with ⟨e,L⟩|⟨e,L,_⟩|⟨e,L,_⟩ <;> rw [hC] at e <;> rw [e] <;> simp_all <;> omega
  have hQ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hκ (mul_nonneg hω'.le hζ.le)) hS.le
  have H' := H.trans hQ
  have hx := neg_abs_le (σ*F)
  rw [hn] at hx
  refine ⟨F,?_,?_⟩
  · have h := bflRole_actual_terminal_child_recenter s t hs c hc N a b T z.graph hT hg
        x he hchild κ q
    dsimp only at h ⊢
    simpa only [F,W,q,add_mul,mul_comm |κ-q|] using h
  · change -(1+(1/64:ℝ))*κ*(ω*ζ z.index*S)/3≤σ*F
    rw [←hW']
    have hEq : ω'*ζ z.index*((1+(1/64:ℝ))*κ)*S=
      (1+(1/64:ℝ))*κ*((3*ω')*ζ z.index*S)/3 := by ring
    rw [hEq] at H'
    rw [show -(1+(1/64:ℝ))*κ*((3*ω')*ζ z.index*S)/3=
      -((1+(1/64:ℝ))*κ*((3*ω')*ζ z.index*S)/3) by ring]
    exact (neg_le_neg H').trans hx

end JSP960.RemovalTerminalLaw
