module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedFiniteAnchorTransfer
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualCentreCaps
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeEqualSignedAfter
public import TrueFourCycleEffectiveSignedNativeTailCalibration
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

def effectiveProxyPhysicalSignedPhaseMass
    (g : Graph) (D : ℝ) (θ : CutEdge g→ℝ→ℝ) (K k₀ k₁ : ℕ) (t : ℝ) : ℝ :=
  ∑ u : GraphVertex g,
    let I := effectivePhysicalSpoke g u
    let R := effectiveNativeRimMatrix g u D θ
    let C₀ := effectiveNormalizedSpokeCentre R (fun x : I=>fun z=>Real.exp (-z)*θ x.val z)
    let C₁ := fun z=>Real.exp z • R z
    let F := fun z=>effectiveMatrixCLM (I:=I)
      (effectiveWeightedLink (effectivePhysicalLink g u D)
        (effectivePhysicalArrivalRatio g u θ z) (effectivePhysicalRimRatio g u θ z))
    let M := fun a b=>D*effectivePhysicalLink g u D a b
    let μ₀ := volume.restrict (Icc 0 t ×ˢ Icc 0 t)
    let μ₁ := volume.restrict (Icc 0 t)
    let P₀ (p : ℕ×ℕ) := effectiveEntryIntegral μ₀ (fun z=>
      effectiveOperatorMatrix (orderedLinkDyson false z.1 F (fun _=>1) p.1 t) *
      C₀ z*(effectiveOperatorMatrix (orderedLinkDyson false z.2 F (fun _=>1) p.2 t))ᵀ)
    let P₁ (p : ℕ×ℕ) := effectiveEntryIntegral μ₁ (fun z=>
      effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p.1 t) *
      C₁ z*(effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p.2 t))ᵀ)
    let A₀ := effectiveProxyTotalLengthPairs K 2\(range (k₀+1) ×ˢ range (k₀+1))
    let A₁ := effectiveProxyTotalLengthPairs K 1\(range (k₁+1) ×ˢ range (k₁+1))
    effectiveOccupiedAbs M (∑ p∈A₀,P₀ p)+effectiveOccupiedAbs M (∑ p∈A₁,P₁ p)

set_option maxHeartbeats 11000000 in
/-- Physical finite signed interior arrays on the actual proposed
common K. Both analytic witnesses are identified by exact phase
profile uniqueness; the bounded norm witness does not reset the
signed physical field. -/
theorem effective_proxy_signed_actual_finite_phase {a v : ℝ} (lower : ℕ)
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ J₀ K₀ k₀ J₁ K₁ k₁ : ℕ,lower≤k₀ ∧ lower≤k₁ ∧
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g : Graph,
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      let T := liveProposals (physicalCompleteOffers n) g
      let hw : ∀ j∈T,Eligible g j := fun _ hq=>(mem_filter.mp hq).2
      let Γ := physicalCatalog g T hw
      let D := lowerCommonD n
      ∀ K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) →
        EffectiveProxyPrivateData Γ (extendMap K) D →
      ∀ t∈Icc 0 (degreeGateNormHorizon D),
        let X := 1+2*Real.log (n:ℝ)
        let d₀ := k₀+1
        let d₁ := k₁+1
        effectiveProxyPhysicalSignedPhaseMass g D (effectiveProxyPrivateClampedRatio Γ K D)
          (effectiveProxySignedTotalCut n) k₀ k₁ t ≤
          (n:ℝ)*((32*effectiveProxyEqualSignedLongB n D J₀ k₀*
            (effectiveProxyEqualSignedLongP n K₀+(d₀:ℝ)*X^d₀))*X^(d₀+1)+
          (4*effectiveProxyEqualSignedLongB n D J₁ k₁*
            (effectiveProxyEqualSignedLongP n K₁+(d₁:ℝ)*X^d₁))*X^d₁)*Real.exp t+2*(n:ℝ)^(-1:ℝ) := by
  classical
  obtain ⟨J₀,K₀,k₀,J₁,K₁,k₁,hk₀,hk₁,hLong⟩ :=
    effective_proxy_native_occupied_signed_equal_long_after lower ha haε hv hvε
  refine ⟨J₀,K₀,k₀,J₁,K₁,k₁,hk₀,hk₁,?_⟩
  filter_upwards [hLong,effective_native_signed_tail_calibration ha haε hv hvε,
    effective_proxy_signed_finite_anchor_transfer 1 k₀ k₁,eventually_ge_atTop (12:ℕ)]
    with n hLong hCal hFinite hn
  intro r g hg T hw Γ D K hK hPr t ht X d₀ d₁
  have hDval : D=sharedBFLD n (lowerCommonSteps n) := by
    unfold D
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  obtain ⟨hD1,hD2,_,_,_⟩ := native_moving_stripe_pointwise n hn (lowerCommonSteps n) le_rfl
  rw [←hDval] at hD1 hD2
  have hD₀ : 0<D := zero_lt_one.trans_le hD1
  have htLog := effective_anchor_horizon_log
    (by exact_mod_cast (show 3≤n by omega)) hD₀ hD2
  have hOne : 1≤n := by omega
  obtain ⟨τ,M,hM,hSigned⟩ := hLong r (lowerCommonSteps n) g hg
  obtain ⟨σ,L,hL,hNorm⟩ := hCal r (lowerCommonSteps n) g hg
  let θ := effectiveProxyPrivateClampedRatio Γ K D
  have hθ₀ : θ=(fun e=>effectiveCavityPhaseRatio Γ τ M D (degreeGateNormHorizon D) e) :=
    effective_proxy_clamped_operator_is_same_private_field Γ τ K hK M hM hD₀
  have hθ₁ : θ=(fun e=>effectiveCavityPhaseRatio Γ σ L D (degreeGateNormHorizon D) e) :=
    effective_proxy_clamped_operator_is_same_private_field Γ σ K hK L hL hD₀
  have hθc (e : CutEdge g) : Continuous (θ e) := by
    rw [hθ₀]
    exact effective_cavity_phase_ratio_continuous Γ τ M D (degreeGateNormHorizon D) e
  have hθB := effective_proxy_signed_private_ratio_band Γ K hD₀ hPr
  have hMr (e : CutEdge g) (z : ℝ) (hz : z∈Icc 0 (degreeGateNormHorizon D)) :
      Real.exp (-z)*θ e z∈Icc (0:ℝ) 1 := by
    rw [hθ₀]
    exact effective_native_survival_phase_model Γ τ M hM hD₀ hz e
  obtain ⟨_,_,hGeometry⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hSort : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>(hGeometry e (List.mem_toFinset.mp he)).1
  have hBound : ∀ e∈g.toFinset,e.2<n := fun e he=>(hGeometry e (List.mem_toFinset.mp he)).2
  let I (u : GraphVertex g) := effectivePhysicalSpoke g u
  let F (u : GraphVertex g) := fun z=>effectiveMatrixCLM (I:=I u)
    (effectiveWeightedLink (effectivePhysicalLink g u D)
      (effectivePhysicalArrivalRatio g u θ z) (effectivePhysicalRimRatio g u θ z))
  let A (u : GraphVertex g) := fun x y=>D*effectivePhysicalLink g u D x y
  let R (u : GraphVertex g) := effectiveNativeRimMatrix g u D θ
  let C₀ (u : GraphVertex g) := effectiveNormalizedSpokeCentre (R u)
    (fun x : I u=>fun z=>Real.exp (-z)*θ x.val z)
  let C₁ (u : GraphVertex g) := fun z=>Real.exp z • R u z
  have hA (u : GraphVertex g) (x y : I u) : A u x y∈Icc (0:ℝ) 1 := by
    unfold A effectivePhysicalLink
    split
    · rw [mul_inv_cancel₀ hD₀.ne']
      exact ⟨zero_le_one,le_rfl⟩
    · simp
  have hNormB (u : GraphVertex g) : Continuous (F u)∧∀ t,‖F u t‖≤8 := by
    have H := hNorm u
    change Continuous (fun z=>effectiveMatrixCLM (I:=I u)
      (effectiveWeightedLink (effectivePhysicalLink g u (sharedBFLD n (lowerCommonSteps n)))
        (effectivePhysicalArrivalRatio g u _ z) (effectivePhysicalRimRatio g u _ z))) ∧ _ at H
    rw [←hDval,←hθ₁] at H
    exact ⟨H.1,H.2.2.1⟩
  have hC (u : GraphVertex g) :=
    effective_proxy_signed_actual_centre_caps hD1 n hOne htLog hSort hBound θ hθc hθB hMr u
  have hFin := hFinite (GraphVertex g) (by exact_mod_cast effective_actual_prefix_vertex_card hg)
    I (fun u=>by exact_mod_cast effective_physical_spoke_card_le n g u hSort hBound)
    A hA F (fun u=>(hNormB u).1) (fun u=>(hNormB u).2)
    C₀ C₁ (fun u=>(hC u).2.1) (fun u=>(hC u).1) t ⟨ht.1,ht.2.trans htLog⟩
    (fun u z hz=>(hC u).2.2.2 z ⟨⟨hz.1.1,hz.1.2.trans ht.2⟩,
      ⟨hz.2.1,hz.2.2.trans ht.2⟩⟩)
    (fun u z hz=>(hC u).2.2.1 z ⟨hz.1,hz.2.trans ht.2⟩)
  have hActual := hSigned t ht.1 (hDval ▸ ht.2)
  rw [←hDval,←hθ₀] at hActual
  exact hFin.trans (add_le_add_right hActual _)

#print axioms effective_proxy_signed_actual_finite_phase
end
end JSP960.TrueFourCycle
