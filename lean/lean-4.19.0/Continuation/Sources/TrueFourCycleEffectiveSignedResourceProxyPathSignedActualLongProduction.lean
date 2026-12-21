module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualLongPhysical
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualFinitePhaseScale
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedBoundaryPhasePositive
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedRetainedTotal
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

/-- Both native phase bounds are evaluated on the literal common limiting
field. All three head thresholds may be chosen above twice the bare
mixing length, so the same selectors later admit the repeat correction. -/
theorem effective_proxy_signed_actual_long_production {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) (s : ℕ) :
    ∃ d₀ d₁ d₂ d : ℕ,2*s≤d₀ ∧ 2*s≤d₁ ∧ 2*s≤d₂ ∧
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g : Graph,
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      let T := liveProposals (physicalCompleteOffers n) g
      let Γ := physicalCatalog g T (fun _ hq=>(mem_filter.mp hq).2)
      let D := lowerCommonD n
      ∀ K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) →
        EffectiveProxyPrivateData Γ (extendMap K) D →
      ∀ (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)],
        (∀ e,Continuous (offLifetimeTail (law e))) →
        (∀ e z,z∈Set.Icc 0 1 → offLifetimeTail (law e) z=Γ.survive (extendMap K) e z) →
      ∀ U∈Set.Icc 0 (degreeGateNormHorizon D),
      let t := effectiveLinkPhysicalTime D U
      let S := effectiveProxyMixedRetainedLengths n
      let I (u : GraphVertex g) := effectivePhysicalSpoke g u
      let F (u : GraphVertex g) (x y : I u) :=
        ∑ L∈S,∑ w : {w : Fin (L-2+3)→I u // w 0=x ∧ w (Fin.last (L-2+2))=y},
          effectiveProxySignedWordCut false d₀ d₁ d₂ (fun _ : Fin (L-2+2)=>clockMeasure)
            (effectiveLabelPathLifetimes w.val (fun x=>law x.val) (effectiveProxyFullRimLaw g u law)) t t
      (∑ u : GraphVertex g,effectiveOccupiedAbs
        (fun x y=>D*effectivePhysicalLink g u D x y) (F u))≤
        (4*(n:ℝ)^(1+v)+8*((n:ℝ)*16*(1+(d:ℝ)*10^d)*(U^d/(d.factorial:ℝ))*U))*D*Real.exp (-U) := by
  classical
  obtain ⟨J₀,K₀,k₀,J₁,K₁,k₁,h₀,h₁,hInner⟩ :=
    effective_proxy_signed_actual_finite_phase (2*s+3) ha haε hv hvε
  obtain ⟨d,_hd,hBoundary⟩ := effective_proxy_signed_actual_boundary_phase ha haε hv hvε
  let d₂ := max d (2*s+3)
  refine ⟨k₀+1,k₁+1,d₂,d,by omega,by omega,(show 2*s≤2*s+3 by omega).trans (le_max_right _ _),?_⟩
  filter_upwards [hInner,hBoundary,effective_proxy_signed_actual_finite_phase_scale
    J₀ K₀ k₀ J₁ K₁ k₁ hv,effective_proxy_signed_retained_total,
    effective_native_signed_tail_calibration ha haε hv hvε,
    eventually_ge_atTop (12:ℕ)] with n hIn hB hScale hLen hCal hn
  intro r g hg T Γ D K hK hPr law hLI hLawC hLaw U hU t S I F
  letI : ∀ e,IsProbabilityMeasure (law e) := hLI
  have hDval : D=sharedBFLD n (lowerCommonSteps n) := by
    unfold D
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  obtain ⟨hD1,_,_,_,_⟩ := native_moving_stripe_pointwise n hn (lowerCommonSteps n) le_rfl
  rw [←hDval] at hD1
  have hD₀ : 0<D := zero_lt_one.trans_le hD1
  let S₀ := degreeGateNormHorizon D
  let θ := effectiveProxyPrivateClampedRatio Γ K D
  let P := effectiveProxySignedBoundaryLengths S d₂
  have hP : ∀ p∈P,d≤p := fun p hp=>
    (le_max_left _ _).trans (effective_proxy_signed_boundary_long_index_bound S d₂ p hp)
  have hPhys (z : ℝ) (hz : z∈Set.Icc 0 S₀) := effective_proxy_phase_in_closed_unit hD₀ hz
  have hM (e : CutEdge g) (z : ℝ) (hz : z∈Set.Icc 0 S₀) :
      offLifetimeTail (law e) (effectiveLinkPhysicalTime D z)=Γ.survive (extendMap K) e
        (effectiveLinkPhysicalTime D z) := hLaw e _ (hPhys z hz)
  have hTail (e : CutEdge g) (z : ℝ) (hz : z∈Set.Icc 0 S₀) :
      offLifetimeTail (law e) (effectiveLinkPhysicalTime D z)=Real.exp (-z)*θ e z := by
    unfold θ effectiveProxyPrivateClampedRatio
    rw [degree_gate_windowClamp_eq hz,hM e z hz,←mul_assoc,←Real.exp_add,
      neg_add_cancel,Real.exp_zero,one_mul]
  have hPos (e : CutEdge g) (z : ℝ) (hz : z∈Set.Icc 0 S₀) :
      0 < offLifetimeTail (law e) (effectiveLinkPhysicalTime D z) := by
    rw [hM e z hz]
    exact (div_pos (Real.exp_pos _) (by norm_num)).trans_le (hPr.bounds z hz e).1
  have hUpper (e : CutEdge g) :
      offLifetimeTail (law e) (effectiveLinkPhysicalTime D U)≤2*Real.exp (-U) := by
    rw [hM e U hU]
    exact (hPr.bounds U hU e).2.1.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _))
  obtain ⟨σ,M,hMlim,hNorm⟩ := hCal r (lowerCommonSteps n) g hg
  have hθ : θ=(fun e=>effectiveCavityPhaseRatio Γ σ M D S₀ e) :=
    effective_proxy_clamped_operator_is_same_private_field Γ σ K hK M hMlim hD₀
  have hθc (e : CutEdge g) : Continuous (θ e) := by
    rw [hθ]
    exact effective_cavity_phase_ratio_continuous Γ σ M D S₀ e
  have hθ₀ (e : CutEdge g) (z : ℝ) : 0≤θ e z :=
    (by norm_num : (0:ℝ)≤1/2).trans
      ((effective_proxy_signed_private_ratio_band Γ K hD₀ hPr e z).1)
  have hBP (u : GraphVertex g) (p : ℕ) (_hp : p∈P) (x y : I u) :
      0≤effectiveProxyActualBoundaryPhaseTerm g u D U θ law p x y := by
    apply effective_proxy_signed_boundary_phase_positive g u hD₀ hU.1 θ hθc hθ₀ law
      (fun e=>hPos e U hU) p x y
    rw [hθ]
    simpa only [←hDval] using (hNorm u).2.2.1
  exact effective_proxy_signed_actual_long_from_phases g hD₀ hU law hLawC θ hθc
    hPhys hTail hPos hUpper n (effectiveProxySignedTotalCut n) k₀ k₁ d₂ hLen
    (by omega) (by omega)
    ((hIn r g hg K hK hPr U hU).trans (hScale hD1 hU.1)) hBP
    (hB r g hg K hK hPr law hLawC hLaw U hU P hP)

#print axioms effective_proxy_signed_actual_long_production
end
end JSP960.TrueFourCycle
