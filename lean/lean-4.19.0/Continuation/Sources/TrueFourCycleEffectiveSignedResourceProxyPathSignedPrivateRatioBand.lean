module

public import TrueFourCycleEffectiveSignedResourceProxyPathUnifiedOperatorField
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCentreNorm
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory Matrix JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

/-- The shared limiting private ratio is clamped to the *actual*
phase window. Its global box follows directly from the one native
solution's survival, and does not require reading clocks outside it. -/
theorem effective_proxy_signed_private_ratio_band
    {T : Type} [DecidableEq T] {g : Graph}
    (Γ : Catalog (E:=CutEdge g) (T:=T))
    (K : C(ClockWindow,(CutEdge g×T)→ℝ)) {D : ℝ} (hD : 0<D)
    (hPr : EffectiveProxyPrivateData Γ (extendMap K) D) :
    let θ := effectiveProxyPrivateClampedRatio Γ K D
    ∀ e z,θ e z∈Icc (1/2:ℝ) 2 := by
  intro θ e z
  let s := degreeGateWindowClamp (degreeGateNormHorizon D) z
  have hS := (degree_gate_normal_horizon_pos D hD).le
  have hs : s∈Icc 0 (degreeGateNormHorizon D) :=
    ⟨le_min hS (le_max_left _ _),min_le_left _ _⟩
  have hPhase : Real.exp s*Real.exp (-s)=1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hLow := mul_le_mul_of_nonneg_left (hPr.bounds s hs e).1 (Real.exp_nonneg s)
  have hUp := mul_le_mul_of_nonneg_left (hPr.bounds s hs e).2.1 (Real.exp_nonneg s)
  unfold θ effectiveProxyPrivateClampedRatio
  change Real.exp s*Γ.survive (extendMap K) e (effectiveLinkPhysicalTime D s)∈Icc (1/2:ℝ) 2
  constructor
  · have hL : Real.exp s*(Real.exp (-s)/2)=1/2 := by
      rw [←mul_div_assoc,hPhase]
    linarith only [hLow,hL]
  · have hU : Real.exp s*(5/4*Real.exp (-s))=5/4 := by
      calc
        _ = (5/4)*(Real.exp s*Real.exp (-s)) := by ring
        _ = _ := by rw [hPhase,mul_one]
    linarith only [hUp,hU]

#print axioms effective_proxy_signed_private_ratio_band
end
end JSP960.TrueFourCycle
