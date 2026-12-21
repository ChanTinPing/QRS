module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryActualLong
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualFinitePhase
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedLongBoundaryReindex
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

def effectiveProxyActualBoundaryPhaseTerm (g : Graph) (u : GraphVertex g)
    (D t : ℝ) (θ : CutEdge g→ℝ→ℝ) (law : CutEdge g→Measure ℝ) (p : ℕ) :
    Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ :=
  let I := effectivePhysicalSpoke g u
  let W := fun z=>effectiveWeightedLink (effectivePhysicalLink g u D)
    (effectivePhysicalArrivalRatio g u θ z) (effectivePhysicalRimRatio g u θ z)
  let F := fun z=> -(effectiveMatrixCLM (I:=I) (W z))
  let R := effectiveNativeRimMatrix g u D θ
  let φ := effectiveLinkPhysicalTime D
  let H := effectiveProxyBoundaryNormalizedCentre R (fun x : I=>law x.val) φ (φ t)
  effectiveEntryIntegral (volume.restrict (Icc (0:ℝ) t)) (fun z=>
    effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p t)*H z)

/-- The true occupied one-arm boundary solver on the same common
limiting private field as the interior operators. The old positive
closed mask is retained and its head order is a fixed integer. -/
theorem effective_proxy_signed_actual_boundary_phase {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ d : ℕ,0<d ∧
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g : Graph,
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      let T := liveProposals (physicalCompleteOffers n) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let Γ := physicalCatalog g T hw
      let D := lowerCommonD n
      ∀ K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) →
        EffectiveProxyPrivateData Γ (extendMap K) D →
      ∀ (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)],
        (∀ e,Continuous (offLifetimeTail (law e))) →
        (∀ e z,z∈Set.Icc (0:ℝ) 1 → offLifetimeTail (law e) z=Γ.survive (extendMap K) e z) →
      ∀ U∈Icc 0 (degreeGateNormHorizon D),∀ len : Finset ℕ,(∀ p∈len,d≤p) →
      let θ := effectiveProxyPrivateClampedRatio Γ K D
      (∑ u : GraphVertex g,effectiveOccupiedAbs (fun x y=>D*effectivePhysicalLink g u D x y)
        (∑ p∈len,effectiveProxyActualBoundaryPhaseTerm g u D U θ law p))≤
        ((n:ℝ)*16*(1+(d:ℝ)*10^d)*(U^d/(d.factorial:ℝ))*U)*D*Real.exp U := by
  classical
  obtain ⟨k,hB⟩:=effective_native_boundary_actual_occupied_long ha haε hv hvε
  refine ⟨k+1,by omega,?_⟩
  filter_upwards [hB,eventually_ge_atTop (12:ℕ)] with n hB hn
  intro r g hg T hw Γ D K hK hPr law hLawI hLawC hLaw U hU len hLen θ
  letI : ∀ e,IsProbabilityMeasure (law e) := hLawI
  have hDval : D=sharedBFLD n (lowerCommonSteps n) := by
    unfold D
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  obtain ⟨hD1,_,_,_,_⟩ := native_moving_stripe_pointwise n hn (lowerCommonSteps n) le_rfl
  have hD₀ : 0<D := zero_lt_one.trans_le (hDval.symm ▸ hD1)
  have hu := effective_proxy_phase_in_closed_unit hD₀ hU
  have hPos (e : CutEdge g) : 0<offLifetimeTail (law e) (effectiveLinkPhysicalTime D U) := by
    rw [hLaw e _ hu]
    exact (div_pos (Real.exp_pos _) (by norm_num)).trans_le (hPr.bounds U hU e).1
  obtain ⟨τ,M,hM,hAt⟩ := hB r (lowerCommonSteps n) g hg
  have hθ : θ=(fun e=>effectiveCavityPhaseRatio Γ τ M D (degreeGateNormHorizon D) e) :=
    effective_proxy_clamped_operator_is_same_private_field Γ τ K hK M hM hD₀
  let C := 16*D*(1+((k+1:ℕ):ℝ)*10^(k+1:ℕ))*
    (U^(k+1)/((k+1).factorial:ℝ))*U*Real.exp U
  have hC : 0≤C := by unfold C;have := hU.1;positivity
  have hAt' (u : GraphVertex g) :
      effectiveOccupiedAbs (fun x y=>D*effectivePhysicalLink g u D x y)
        (∑ p∈len,effectiveProxyActualBoundaryPhaseTerm g u D U θ law p)≤C := by
    have H := hAt u U hU.1 (hDval ▸ hU.2) len hLen
      (fun x=>law x.val) (fun x=>hLawC x.val) (effectiveLinkPhysicalTime D U) (fun x=>hPos x.val)
    change effectiveOccupiedAbs _ (∑ p∈len,effectiveProxyActualBoundaryPhaseTerm g u _ U _ law p)≤_ at H
    rw [←hDval,←hθ] at H
    exact H
  exact (effective_actual_prefix_sum_anchors hg _ hC hAt').trans_eq (by unfold C;ring)

#print axioms effective_proxy_signed_actual_boundary_phase
end
end JSP960.TrueFourCycle
