module

public import TrueFourCycleEffectiveSignedResourceProxyPathSuffixOperator
public import TrueFourCycleEffectiveSignedResourceProxyPathCanonicalPortSameField
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Real Finset Filter Set
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.FirstMoment
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open scoped Classical Topology BigOperators
noncomputable section

def effectiveProxyPrivateClampedRatio
    {E T : Type} [DecidableEq T] (Γ : Catalog (E:=E) (T:=T))
    (K : C(ClockWindow,(E×T)→ℝ)) (D : ℝ) (e : E) (x : ℝ) : ℝ :=
  let u := degreeGateWindowClamp (degreeGateNormHorizon D) x
  Real.exp u * Γ.survive (extendMap K) e (effectiveLinkPhysicalTime D u)

theorem effective_proxy_clamped_operator_is_same_private_field
    {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]
    (Γ : Catalog (E:=E) (T:=T)) (τ : T)
    (K : C(ClockWindow,(E×T)→ℝ)) (hK : Tendsto Γ.depthMap atTop (𝓝 K))
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (Γ.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    {D : ℝ} (hD : 0<D) :
    effectiveProxyPrivateClampedRatio Γ K D=
      effectiveCavityPhaseRatio Γ τ M D (degreeGateNormHorizon D) := by
  funext e x
  let u := degreeGateWindowClamp (degreeGateNormHorizon D) x
  have hNorm : 0≤degreeGateNormHorizon D :=
    (degree_gate_normal_horizon_pos D hD).le
  have hu : u∈Icc 0 (degreeGateNormHorizon D) :=
    ⟨le_min hNorm (le_max_left _ _),min_le_left _ _⟩
  have h := effective_proxy_operator_is_same_private_field Γ τ K hK M hM hD hu e
  change Real.exp u * Γ.survive (extendMap K) e (effectiveLinkPhysicalTime D u) = _
  rw [h]
  have hC : effectiveCavityPhaseRatio Γ τ M D (degreeGateNormHorizon D) e u=
      effectiveCavityPhaseRatio Γ τ M D (degreeGateNormHorizon D) e x := by
    unfold effectiveCavityPhaseRatio
    rw [degree_gate_windowClamp_eq hu]
  rw [hC,←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

/-- Same literal full suffix private field with the already verified
signed operator package. In the caller use the actual cone-port
relative theorem with this K's depth-map limit uniqueness. -/
theorem effective_proxy_actual_suffix_operator_on_private_field
    {a v : ℝ} (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ J I : ℕ,∀ᶠ N : ℕ in atTop,∀ r : ℕ,∀ g,
      degreeGateStrongPrefix N r a (lowerCommonSteps N) g →
      let D := lowerCommonD N
      let os := suffixCatalog (physicalCompleteOffers N) g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      ∀ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),
        Tendsto Γ.depthMap atTop (𝓝 K) →
        EffectiveProxyPhysicalOperatorPackage g D N J I
          (effectiveProxyPrivateClampedRatio Γ K D) := by
  obtain ⟨J,I,h⟩:=effective_proxy_suffix_operator_package ha haε hv hvε
  refine ⟨J,I,?_⟩
  filter_upwards [h,eventually_ge_atTop (12:ℕ)] with N hO hN
  intro r g hg D os Γ K hK
  obtain ⟨τ,M,hM,hUse⟩:=hO r g hg
  have hRow := native_moving_stripe_pointwise N hN (lowerCommonSteps N) le_rfl
  have hD : 0<D := zero_lt_one.trans_le hRow.1
  rw [effective_proxy_clamped_operator_is_same_private_field Γ τ K hK M hM hD]
  exact hUse

#print axioms effective_proxy_actual_suffix_operator_on_private_field
end
end JSP960.TrueFourCycle
