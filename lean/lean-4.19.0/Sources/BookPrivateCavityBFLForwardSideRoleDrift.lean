module

public import BookPrivateCavityBFLForwardSideRoleWords
public import RemovalTerminalLawEarlyTrackingBFLRoleFeedback
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

set_option maxHeartbeats 1500000 in
/-- Actual side instance supplied directly to the shared-role hypothesis
of the one-step drift assembler. -/
theorem physical_side_role_shared_drift {N : ℕ} (P U V : LadderState)
    (hP : LadderGood P) (hU : LadderGood U) (hV : LadderGood V)
    (I : Finset ℕ) (σ : ℕ→ℕ)
    (gU : BFLSideRoleGeometry P U I σ) (gV : BFLSideRoleGeometry P V I σ)
    (a b : Fin N) (T : Finset Offer) (g : Graph) (ed : Edge) (he : ed∈P.edges)
    (κ y z rx ry rz q : ℝ)
    (hx : 0≤rx) (hy : 0≤ry) (hz : 0≤rz)
    (hne : (ladderLiveRoster P hP.1 N a b g).Nonempty)
    (hX : ∀ f∈ladderLiveRoster P hP.1 N a b g,
      |((trackingWedges T g (canonicalEdge (bflVertex P f ed.1) (bflVertex P f ed.2))).card:ℝ)-κ|≤rx)
    (hY : ∀ f∈ladderLiveRoster P hP.1 N a b g,
      |((fullSideLadderRoster U hU I (sideRoleChooseRoot P σ f) g).card:ℝ)-y|≤ry)
    (hZ : ∀ f∈ladderLiveRoster P hP.1 N a b g,
      |((fullSideLadderRoster V hV I (sideRoleChooseRoot P σ f) g).card:ℝ)-z|≤rz) :
    let R := (bflRootedCopies P hP.1 N a b g:ℝ)
    let X := (bflRootedCopies U hU.1 N a b g:ℝ)-q*(bflRootedCopies V hV.1 N a b g:ℝ)
    let E := (σ ed.1,σ ed.2)
    |bflRoleNumerator U hU.1 N a b T g E-q*bflRoleNumerator V hV.1 N a b T g E-κ*X|≤
      R*rx*ry+|q| *(R*rx*rz)+rx*|X| := by
  dsimp only
  have H := side_role_signed_shared P U V hP hU hV σ gU.bound gV.bound gU.injective gU.root0
    gU.root1 I gU.rootImage gU.edges gV.edges a b T g ed he κ y z rx ry rz q hx hy hz hne hX hY hZ
  have hμ := bflRole_mean_in_corridor (ladderLiveRoster P hP.1 N a b g) hne
    (fun f => ((trackingWedges T g (canonicalEdge (bflVertex P f ed.1) (bflVertex P f ed.2))).card:ℝ))
    κ rx hX
  exact bflRole_replace_mean _ _ _ κ _ rx H hμ

set_option maxHeartbeats 1500000 in
/-- Actual side instance supplied directly to the terminal-role
hypothesis of the one-step drift assembler. -/
theorem physical_side_role_terminal_drift {N : ℕ} (P U : LadderState)
    (hP : LadderGood P) (hU : LadderGood U)
    (I : Finset ℕ) (σ : ℕ→ℕ) (G : BFLSideRoleGeometry P U I σ)
    (a b : Fin N) (T : Finset Offer) (g : Graph) (ed : ℕ) (he : (ed,P.last)∈P.edges)
    (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N) (hg : ∀ e∈g,e.1<e.2)
    (κ y rx ry : ℝ) (hx : 0≤rx) (hy : 0≤ry)
    (hne : (ladderLiveRoster P hP.1 N a b g).Nonempty)
    (hX : ∀ f∈ladderLiveRoster P hP.1 N a b g,
      |((trackingWedges T g (canonicalEdge (bflVertex P f ed) (bflVertex P f P.last))).card:ℝ)-κ|≤rx)
    (hY : ∀ f∈ladderLiveRoster P hP.1 N a b g,
      |((fullSideLadderRoster U hU I (sideRoleChooseRoot P σ f) g).card:ℝ)-y|≤ry) :
    let R := (bflRootedCopies P hP.1 N a b g:ℝ)
    let W := (bflRootedCopies U hU.1 N a b g:ℝ)
    let A := (bflRootedCopies (ladderAppend P (some ed))
      (by have H:=hP.1; change 1≤P.last+1; omega) N a b g:ℝ)
    let E := (σ ed,σ P.last)
    |bflRoleNumerator U hU.1 N a b T g E-κ*W-(W/R)*(A-κ*R)|≤
      R*rx*ry+(P.last+1:ℝ)*W := by
  dsimp only
  let R := (bflRootedCopies P hP.1 N a b g:ℝ)
  let W := (bflRootedCopies U hU.1 N a b g:ℝ)
  let A := (bflRootedCopies (ladderAppend P (some ed))
    (by have H:=hP.1; change 1≤P.last+1; omega) N a b g:ℝ)
  let C := bflRoleNumerator P hP.1 N a b T g (ed,P.last)
  have hR : 0<R := by
    have H := Finset.card_pos.mpr hne
    change (0:ℝ)<((ladderLiveRoster P hP.1 N a b g).card:ℝ)
    exact_mod_cast H
  have hW : 0≤W := Nat.cast_nonneg _
  have H := side_role_covariance_transfer P U hP hU σ G.bound G.injective G.root0 G.root1
    I G.rootImage G.edges a b T g (ed,P.last) he κ y rx ry hx hy hne hX hY
  have hTri := bflRole_append_triangle_error P hP N a b T g hT hg ed he
  dsimp only at hTri
  have hA : |C-A|≤(P.last+1:ℝ)*R := by
    apply abs_le.mpr
    change A≤C ∧ C≤A+(P.last+1:ℝ)*R at hTri
    constructor
    · have hh : 0≤(P.last+1:ℝ)*R := by positivity
      linarith only [hTri.1,hh]
    · linarith only [hTri.2]
  have hF := bflRole_append_feedback_bound _ W R A κ C ((P.last+1:ℝ)*R) (R*rx*ry) hR H hA
  have hEq : ((P.last+1:ℝ)*R)*|W|/R=(P.last+1:ℝ)*W := by
    rw [abs_of_nonneg hW]
    field_simp

  simpa only [hEq] using hF

end JSP960.BookPrivateCavity

