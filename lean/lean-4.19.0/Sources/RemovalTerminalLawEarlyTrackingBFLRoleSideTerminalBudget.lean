module

public import RemovalTerminalLawEarlyTrackingBFLRoleSideBudget
public import RemovalTerminalLawEarlyTrackingBFLRoleTerminalRecenter
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity BookJointSurvival

theorem bflRole_terminal_side_quantitative {N : ℕ} (P U : LadderState)
    (hP : LadderGood P) (hU : LadderGood U)
    (I : Finset ℕ) (σ : ℕ→ℕ) (G : BFLSideRoleGeometry P U I σ)
    (a b : Fin N) (T : Finset Offer) (g : Graph) (ed : ℕ) (he : (ed,P.last)∈P.edges)
    (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N) (hg : ∀ e∈g,e.1<e.2)
    (p κ r η F q : ℝ)
    (hr : 0≤r) (hη : 0≤η) (hF : 0≤F)
    (hA : (bflRootedCopies P hP.1 N a b g:ℝ)≤2*bflTemplateScale N p P)
    (hSc : bflTemplateScale N p P*F=bflTemplateScale N p U)
    (hne : (ladderLiveRoster P hP.1 N a b g).Nonempty)
    (hX : ∀ e∈g,|((trackingWedges T g e).card:ℝ)-κ|≤r)
    (hY : ∀ f∈ladderLiveRoster P hP.1 N a b g,
      |((fullSideLadderRoster U hU I (sideRoleChooseRoot P σ f) g).card:ℝ)-F|≤η*F) :
    let R := (bflRootedCopies P hP.1 N a b g:ℝ)
    let W := (bflRootedCopies U hU.1 N a b g:ℝ)
    let A := (bflRootedCopies (ladderAppend P (some ed))
      (by have H:=hP.1; change 1≤P.last+1; omega) N a b g:ℝ)
    let E := (σ ed,σ P.last)
    |bflRoleNumerator U hU.1 N a b T g E-κ*W-(W/R)*(A-q*R)|≤
      2*r*η*bflTemplateScale N p U+((P.last+1:ℝ)+|κ-q|)*W := by
  have hA' : ∀ f∈ladderLiveRoster P hP.1 N a b g,
      |((trackingWedges T g (canonicalEdge (bflVertex P f ed) (bflVertex P f P.last))).card:ℝ)-κ|≤r :=
    fun f hf => hX _ (((bflRootedCopies_mem_iff P hP.1 N a b g f).mp hf).2.2.2 _ he)
  have hPos : (0:ℝ)<(bflRootedCopies P hP.1 N a b g:ℝ) := by
    have H := Finset.card_pos.mpr hne
    exact_mod_cast H
  have H := physical_side_role_terminal_drift P U hP hU I σ G a b T g ed he hT hg
    κ F r (η*F) hr (mul_nonneg hη hF) hne hA' hY
  dsimp only at H ⊢
  have H' := bflRole_feedback_recenter_matched _ _ _ _ κ q _ (Nat.cast_nonneg _) hPos H
  refine H'.trans ?_
  have H'' : (bflRootedCopies P hP.1 N a b g:ℝ)*r*(η*F)≤2*r*η*bflTemplateScale N p U := by
    calc
      _ ≤ 2*bflTemplateScale N p P*r*(η*F) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hr) (mul_nonneg hη hF)
      _ = _ := by rw [←hSc]; ring
  have E : ((P.last+1:ℝ)+|κ-q|)*(bflRootedCopies U hU.1 N a b g:ℝ)=
      (P.last+1:ℝ)*(bflRootedCopies U hU.1 N a b g:ℝ)+
       (bflRootedCopies U hU.1 N a b g:ℝ)*|κ-q| := by ring
  rw [E]
  simpa only [add_assoc] using add_le_add_left (add_le_add_left H'' _) _

end JSP960.RemovalTerminalLaw
