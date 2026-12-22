module

-- Source only. The actual same-K generator pays the signed triangle tail.
public import TrueFourCycleAdjacentOpenActualBoundaryInterior
public import TrueFourCycleAdjacentOpenNativeInteriorTailScale
public import TrueFourCycleEffectiveSignedNativeTailCalibration
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualCentreCaps
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set MeasureTheory Matrix JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 8000000 in
/-- Actual one-star comparison from the short signed triangle to the full
nonautonomous evolution. The missing mask is exact, and the operator
field is the same limiting K used for the probe-law trim. -/
theorem eventually_adjacent_open_actual_interior_tail {a v : ℝ}
    (ha : 0<a) (haη : a/4≤2*sharedCutEta) (hv : 0<v) (hvη : v≤canonicalBFLGamma/10000)
    (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g : Graph,
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      let D := lowerCommonD n
      let os := suffixCatalog (physicalCompleteOffers n) g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      ∀ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),
        Tendsto Γ.depthMap atTop (𝓝 K) → EffectiveProxyPrivateData Γ (extendMap K) D →
        ∀ (u : GraphVertex g),
        let θ := effectiveProxyPrivateClampedRatio Γ K D
        (∑ x : effectivePhysicalSpoke g u,∑ y : effectivePhysicalSpoke g u,
          if adjacentOpenPhysicalMissingPair g u x y then
            |adjacentOpenSamePrivateFiniteMain n g u D θ x y-adjacentOpenSamePrivateMain g u D θ x y|
          else 0)≤(n:ℝ)^(-B) := by
  filter_upwards [eventually_adjacent_open_native_interior_tail_scale B,
    effective_native_signed_tail_calibration ha haη hv hvη,
    eventually_ge_atTop (12:ℕ)] with n hTail hCal hn
  intro r g hg D os Γ K hK hPr u θ
  have hDval : D=sharedBFLD n (lowerCommonSteps n) := by
    unfold D
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  obtain ⟨hD1,hD2,_,_,_⟩ := native_moving_stripe_pointwise n hn (lowerCommonSteps n) le_rfl
  rw [←hDval] at hD1 hD2
  have hD : 0<D := zero_lt_one.trans_le hD1
  let U := degreeGateNormHorizon D
  have hU : U∈Set.Icc (0:ℝ) (Real.log (n:ℝ)) :=
    ⟨(degree_gate_normal_horizon_pos D hD).le,effective_anchor_horizon_log
      (by exact_mod_cast (show 3≤n by omega)) hD hD2⟩
  have hField (T : Finset Offer) (hT : T=liveProposals (physicalCompleteOffers n) g)
      (hw : ∀ q∈T,Eligible g q) :
      let C := physicalCatalog g T hw
      ∃ σ : CutFace T, ∃ L : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)),
        Tendsto (C.degreeGateParameterContinuousDepth σ) atTop (𝓝 L) ∧
        let ψ := fun e=>effectiveCavityPhaseRatio C σ L D U e
        let F := fun z=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u)
          (effectiveWeightedLink (effectivePhysicalLink g u D)
            (effectivePhysicalArrivalRatio g u ψ z) (effectivePhysicalRimRatio g u ψ z))
        Continuous F ∧ ∀ t,‖F t‖≤8 := by
    subst T
    obtain ⟨σ,L,hL,hC⟩ := hCal r (lowerCommonSteps n) g hg
    intro C
    refine ⟨σ,L,hL,?_⟩
    have H := hC u
    unfold U
    rw [hDval]
    exact ⟨H.1,H.2.2.1⟩
  obtain ⟨σ,L,hL,hCal⟩ := hField os.toFinset (by simp [os,suffixCatalog])
    (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
  have hθeq : θ=(fun e=>effectiveCavityPhaseRatio Γ σ L D U e) :=
    effective_proxy_clamped_operator_is_same_private_field Γ σ K hK L hL hD
  have hθc (e : CutEdge g) : Continuous (θ e) := by
    rw [hθeq]
    exact effective_cavity_phase_ratio_continuous Γ σ L D U e
  have hθB := effective_proxy_signed_private_ratio_band Γ K hD hPr
  have hm (e : CutEdge g) (z : ℝ) (hz : z∈Set.Icc 0 U) : Real.exp (-z)*θ e z∈Set.Icc (0:ℝ) 1 := by
    rw [hθeq]
    exact effective_native_survival_phase_model Γ σ L hL hD hz e
  obtain ⟨_,_,hGeom⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hG : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>(hGeom e (List.mem_toFinset.mp he)).1
  have hN : ∀ e∈g.toFinset,e.2<n := fun e he=>(hGeom e (List.mem_toFinset.mp he)).2
  let I := effectivePhysicalSpoke g u
  let M : Matrix I I ℝ := fun x y=>if adjacentOpenPhysicalMissingPair g u x y then 1 else 0
  have hM (x y : I) : M x y∈Set.Icc (0:ℝ) 1 := by
    unfold M
    split <;> norm_num
  let F := fun z=>effectiveMatrixCLM (I:=I)
    (effectiveWeightedLink (effectivePhysicalLink g u D)
      (effectivePhysicalArrivalRatio g u θ z) (effectivePhysicalRimRatio g u θ z))
  let R := effectiveNativeRimMatrix g u D θ
  let C₀ := effectiveNormalizedSpokeCentre R (fun x : I=>fun z=>Real.exp (-z)*θ x.val z)
  let C₁ := fun z=>Real.exp z • R z
  have hF : Continuous F∧∀ t,‖F t‖≤8 := by
    unfold F
    rw [hθeq]
    exact hCal
  have hC := effective_proxy_signed_actual_centre_caps hD1 n (by omega) hU.2 hG hN θ hθc hθB hm u
  let J := adjacentOpenNativeLongStart n-1
  have hJ : 2≤J := hTail.1
  let q (x : I) := Real.exp (-U)*θ x.val U
  have hq (x : I) : |q x|≤2 := by
    exact (abs_of_nonneg (hm x.val U ⟨hU.1,le_rfl⟩).1).le.trans
      ((hm x.val U ⟨hU.1,le_rfl⟩).2.trans (by norm_num))
  have hCₙ : 0≤32*(n:ℝ)^3 := by positivity
  have H := adjacent_open_two_signed_interior_tail M (fun x y=>(hM x y).1) F C₀ C₁
    hF.1 hC.2.1 hC.1 hU.1 (by norm_num : (0:ℝ)≤8) hCₙ
    (by norm_num : (0:ℝ)≤2) hF.2 hC.2.2.2 hC.2.2.1 q hq J hJ
  dsimp only at H
  refine (le_of_eq ?_).trans (H.trans
    (hTail.2 I (by exact_mod_cast effective_physical_spoke_card_le n g u hG hN) M hM U hU))
  unfold effectiveOccupiedAbs adjacentOpenSamePrivateFiniteMain adjacentOpenSamePrivateMain
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : adjacentOpenPhysicalMissingPair g u x y
  · simp only [M,ite_eq_left h,one_mul,adjacentOpenEndpointWeighted,Matrix.sub_apply]
    rw [abs_sub_comm]
    rw [mul_sub,sub_mul]
    rfl
  · simp only [M,ite_eq_right h,zero_mul]

#print axioms eventually_adjacent_open_actual_interior_tail
end
end JSP960.TrueFourCycle
