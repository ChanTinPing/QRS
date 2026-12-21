module

public import RemovalTerminalLawEarlyTrackingBFLRoleCodegreeCorridor
public import RemovalTerminalLawEarlyTrackingBFLRoleFirstRootRecenter
public import RemovalTerminalLawEarlyTrackingBFLRoleWeights
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookJointSurvival

set_option maxHeartbeats 1700000 in
theorem bflRole_first_root_terminal_before_exit
    {N M : ℕ} (hM : 3≤M) (p ζ : ℕ→ℝ) (z : TrackingState)
    (a b : Fin N) (hab : a≠b) (T : Finset Offer)
    (hT : ∀ u,u∈T ↔ faceVerts u⊆Finset.range N) (hg : ∀ e∈z.graph,e.1<e.2)
    (κ σ : ℝ) (hσ : |σ|=1) (hp : 0<p z.index) (hζ : 0<ζ z.index)
    (hκ : (N:ℝ)*(p z.index)^2≤(1+(1/64:ℝ))*κ)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M p ζ j z<1) :
    let W := (bflRootedCopies bflPairLadder (by decide) N a b z.graph:ℝ)
    let q := (N:ℝ)*(p z.index)^2
    let S := bflTemplateScale N (p z.index) bflPairLadder
    let B := bflSignedWeight M 1 0*ζ z.index*S
    ∃ F : ℝ,|bflRoleNumerator bflPairLadder (by decide) N a b T z.graph (0,2)-κ*W-F|
      ≤ (3+|κ-q|)*W ∧ -(1+(1/64:ℝ))*κ*B/3≤σ*F := by
  let W := (bflRootedCopies bflPairLadder (by decide) N a b z.graph:ℝ)
  let q := (N:ℝ)*(p z.index)^2
  let t := ladderAppend bflPairLadder (some 1)
  let F := (bflRootedCopies t (by decide) N b a z.graph:ℝ)-q*W
  let S := bflTemplateScale N (p z.index) bflPairLadder
  let ω' := bflSignedWeight M 2 0
  have hN : 0<(N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have hS : 0<S := bflTemplateScale_pos _ _ hN hp _
  have hω' : 0<ω' := by unfold ω' bflSignedWeight; positivity
  have hW : bflRootedCopies bflPairLadder (by decide) N b a z.graph =
      bflRootedCopies bflPairLadder (by decide) N a b z.graph := by
    rw [bflRole_one_count a b hab z.graph T hT hg,bflRole_one_count b a hab.symm z.graph T hT hg]
    simp [canonicalEdge,min_comm,max_comm]
  have hP : LadderGood bflPairLadder := (ladderStep_good_count emptyLadder _ .one (by simp [LadderGood,emptyLadder]) (by rfl)).1
  have hTg : LadderGood t := (ladderStep_good_count bflPairLadder t .one hP (by rfl)).1
  have H := bflRole_actual_child_under_strips hM p ζ z b a hab.symm [.one] .one bflPairLadder t
    hP hTg (bflRole_ones_bounded M 2 hM (by omega)) rfl rfl hp hζ hGood
  dsimp only at H
  rw [hW] at H
  change |F|≤ω'*ζ z.index*q*S at H
  have hn : |σ*F|=|F| := by rw [abs_mul,hσ,one_mul]
  have hWeight : 3*ω'=bflSignedWeight M 1 0 := bflSignedWeight_extend M 1 0 (by simp; omega)
  have hQ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hκ (mul_nonneg hω'.le hζ.le)) hS.le
  have H' := H.trans hQ
  have hx := neg_abs_le (σ*F)
  rw [hn] at hx
  refine ⟨F,?_,?_⟩
  · have h := bflPairLadder_true_firstRoot_recenter a b hab T z.graph hT hg κ q
    dsimp only at h ⊢
    simpa only [F,W,q,t,add_mul,mul_comm |κ-q|] using h
  · change -(1+(1/64:ℝ))*κ*(bflSignedWeight M 1 0*ζ z.index*S)/3≤σ*F
    rw [←hWeight]
    rw [show -(1+(1/64:ℝ))*κ*((3*ω')*ζ z.index*S)/3=
      -(ω'*ζ z.index*((1+(1/64:ℝ))*κ)*S) by ring]
    exact (neg_le_neg H').trans hx

end JSP960.RemovalTerminalLaw
