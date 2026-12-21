module

public import RemovalTerminalLawEarlyTrackingBFLRoleInheritedBudget
public import BookPrivateCavityBFLForwardSideRoleDrift
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity

theorem bflRole_inherited_side_quantitative {N : ℕ} (P U V : LadderState)
    (hP : LadderGood P) (hU : LadderGood U) (hV : LadderGood V)
    (I : Finset ℕ) (σ : ℕ→ℕ)
    (gU : BFLSideRoleGeometry P U I σ) (gV : BFLSideRoleGeometry P V I σ)
    (a b : Fin N) (T : Finset Offer) (g : Graph) (ed : Edge) (he : ed∈P.edges)
    (p κ r η F F' q : ℝ)
    (hp : 0<p) (hr : 0≤r) (hη : 0≤η) (hF : 0≤F) (hF' : 0≤F') (hq : 0≤q)
    (hA : (bflRootedCopies P hP.1 N a b g:ℝ)≤2*bflTemplateScale N p P)
    (hSc : bflTemplateScale N p P*F=bflTemplateScale N p U)
    (hSv : bflTemplateScale N p P*F'=bflTemplateScale N p V)
    (hQ : bflTemplateScale N p U=q*bflTemplateScale N p V)
    (hDiff : |(bflRootedCopies U hU.1 N a b g:ℝ)-q*(bflRootedCopies V hV.1 N a b g:ℝ)|
      ≤η*bflTemplateScale N p U)
    (hne : (ladderLiveRoster P hP.1 N a b g).Nonempty)
    (hX : ∀ e∈g,|((trackingWedges T g e).card:ℝ)-κ|≤r)
    (hY : ∀ f∈ladderLiveRoster P hP.1 N a b g,
      |((fullSideLadderRoster U hU I (sideRoleChooseRoot P σ f) g).card:ℝ)-F|≤η*F)
    (hZ : ∀ f∈ladderLiveRoster P hP.1 N a b g,
      |((fullSideLadderRoster V hV I (sideRoleChooseRoot P σ f) g).card:ℝ)-F'|≤η*F') :
    let X := (bflRootedCopies U hU.1 N a b g:ℝ)-q*(bflRootedCopies V hV.1 N a b g:ℝ)
    let E := (σ ed.1,σ ed.2)
    |bflRoleNumerator U hU.1 N a b T g E-q*bflRoleNumerator V hV.1 N a b T g E-κ*X|≤
      5*r*η*bflTemplateScale N p U := by
  have hN : 0<(N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have hSp := bflTemplateScale_pos N p hN hp P
  have hqF : q*F'=F := by
    apply (mul_left_cancel₀ hSp.ne')
    rw [show bflTemplateScale N p P*(q*F')=q*(bflTemplateScale N p P*F') by ring,hSv,hSc,hQ]
  have hA' : ∀ f∈ladderLiveRoster P hP.1 N a b g,
      |((trackingWedges T g (canonicalEdge (bflVertex P f ed.1) (bflVertex P f ed.2))).card:ℝ)-κ|≤r :=
    fun f hf => hX _ (((bflRootedCopies_mem_iff P hP.1 N a b g f).mp hf).2.2.2 ed he)
  have H := physical_side_role_shared_drift P U V hP hU hV I σ gU gV a b T g ed he
    κ F F' r (η*F) (η*F') q hr (mul_nonneg hη hF) (mul_nonneg hη hF') hne hA' hY hZ
  dsimp only at H ⊢
  rw [abs_of_nonneg hq] at H
  exact H.trans (bflRole_inherited_matched_box_budget _ _ F F' _ _ q r η _ _
    (Nat.cast_nonneg _) hF hF' hq hr hη hA hSc hqF le_rfl le_rfl hDiff)

end JSP960.RemovalTerminalLaw
