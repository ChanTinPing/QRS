module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualBoundaryPhase
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory Matrix
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- The one-arm phase terms can absorb the alternating boundary signs
absolutely only after recognizing this positive matrix. This does
not claim symmetry or positivity for either signed interior arm. -/
theorem effective_proxy_signed_boundary_phase_positive
    (g : Graph) (u : GraphVertex g) {D U : ℝ} (hD : 0<D) (_hU : 0≤U)
    (θ : CutEdge g→ℝ→ℝ) (hθc : ∀ e,Continuous (θ e))
    (hθ : ∀ e z,0≤θ e z)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hLife : ∀ e,0<offLifetimeTail (law e) (effectiveLinkPhysicalTime D U))
    (p : ℕ) (x y : effectivePhysicalSpoke g u) :
    let W := fun z=>effectiveWeightedLink (effectivePhysicalLink g u D)
      (effectivePhysicalArrivalRatio g u θ z) (effectivePhysicalRimRatio g u θ z)
    (∀ z,‖effectiveMatrixCLM (W z)‖≤8) →
    0≤effectiveProxyActualBoundaryPhaseTerm g u D U θ law p x y := by
  classical
  intro W _hWcap
  let I := effectivePhysicalSpoke g u
  let R := effectiveNativeRimMatrix g u D θ
  let φ := effectiveLinkPhysicalTime D
  let m := fun x : I=>law x.val
  let H := effectiveProxyBoundaryNormalizedCentre R m φ (φ U)
  let F := fun z=>-(effectiveMatrixCLM (W z))
  have hθR (z : ℝ) (i j : I) : 0≤effectivePhysicalRimRatio g u θ z i j := by
    unfold effectivePhysicalRimRatio
    dsimp only
    split <;> first | exact hθ _ _ | norm_num
  have hR₀ (z : ℝ) (i j : I) : 0≤R z i j := by
    unfold R effectiveNativeRimMatrix
    exact mul_nonneg (effective_physical_link_nonneg g u hD.le _ _) (hθR z i j)
  have hW₀ (z : ℝ) (i j : I) : 0≤W z i j := by
    unfold W effectiveWeightedLink effectivePhysicalArrivalRatio
    exact mul_nonneg (mul_nonneg (effective_physical_link_nonneg g u hD.le _ _) (hθ _ _)) (hθR z i j)
  have hWc : Continuous W := by
    unfold W
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    exact (continuous_const.mul (hθc b.val)).mul
      (effective_physical_rim_ratio_continuous g u θ hθc a b)
  have hH (z : ℝ) (a b : I) : 0≤H z a b := by
    unfold H effectiveProxyBoundaryNormalizedCentre
    rw [Matrix.mul_diagonal]
    exact mul_nonneg (hR₀ z a b) (mul_nonneg (Real.exp_nonneg _)
      (div_nonneg (effective_spoke_cov_nonnegative_le_either (m b) (φ z) (φ U)).1 (hLife b.val).le))
  change 0≤∫ z,(effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p U)*H z) x y
     ∂volume.restrict (Icc (0:ℝ) U)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc (0:ℝ) U) measurableSet_Icc] with z hz
  rw [Matrix.mul_apply]
  exact sum_nonneg fun j _=>mul_nonneg
    (effective_proxy_unsigned_dyson_entry_nonneg W hWc hW₀ p hz.2 x j) (hH z j y)

#print axioms effective_proxy_signed_boundary_phase_positive
end
end JSP960.TrueFourCycle
