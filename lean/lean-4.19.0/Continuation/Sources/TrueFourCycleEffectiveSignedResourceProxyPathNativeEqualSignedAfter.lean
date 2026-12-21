module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeEqualSignedLong
public import TrueFourCycleEffectiveSignedResourceProxyPathSpokeTopAfter
public import TrueFourCycleEffectiveSignedResourceProxyPathFaceTopAfter
public import TrueFourCycleEffectiveSignedResourceProxyPathEqualSignedNumerics
public import TrueFourCycleEffectiveSignedPrefixSingleFaceTop
public import TrueFourCycleEffectiveMixedNativeSpokeFaceJoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory Filter
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped BigOperators Topology Classical
noncomputable section

set_option maxHeartbeats 6000000 in
/-- On the actual fixed positive phase, both occupied signed long
words use the very same native field. Each retains one exponential
after summing all true vertex anchors. Short, repeated, induced-chord
and finite trim corrections are separate from this operator step. -/
theorem effective_proxy_native_occupied_signed_equal_long_after {a v : ℝ}
    (lower : ℕ) (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ J₀ K₀ k₀ J₁ K₁ k₁ : ℕ, lower≤k₀ ∧ lower≤k₁ ∧ ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ,∀ g,
      degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ p∈T,Eligible g p := fun _ hp=>(mem_filter.mp hp).2
      let C := physicalCatalog g T hw
      ∃ τ : CutFace T, ∃ M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)),
        Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        ∀ t,0≤t → t≤degreeGateNormHorizon h →
        let X := 1+2*Real.log N
        let d₀ := k₀+1
        let d₁ := k₁+1
        let θ := fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e
        (∑ u : GraphVertex g,
          let A := effectivePhysicalLink g u h
          let F := fun s=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u)
            (effectiveWeightedLink A (effectivePhysicalArrivalRatio g u θ s)
              (effectivePhysicalRimRatio g u θ s))
          let R := effectiveNativeRimMatrix g u h θ
          let H := effectiveNormalizedSpokeCentre R
            (fun x : effectivePhysicalSpoke g u=>fun s=>Real.exp (-s)*θ x.val s)
          let B := fun x y=>h*A x y
          effectiveNativeMixedSpokeScore F B H k₀ t t+
            effectiveNativeMixedFaceScore F B (fun s=>Real.exp s • R s) k₁ t t) ≤
          (N:ℝ)*((32*effectiveProxyEqualSignedLongB N h J₀ k₀*
            (effectiveProxyEqualSignedLongP N K₀+(d₀:ℝ)*X^d₀))*X^(d₀+1)+
          (4*effectiveProxyEqualSignedLongB N h J₁ k₁*
            (effectiveProxyEqualSignedLongP N K₁+(d₁:ℝ)*X^d₁))*X^d₁)*Real.exp t := by
  obtain ⟨J₀,K₀,k₀,hk₀,h₀⟩ := effective_proxy_native_spoke_actual_occupied_long_after lower ha haε hv hvε
  obtain ⟨J₁,K₁,k₁,hk₁,h₁⟩ := effective_proxy_native_face_actual_occupied_long_after lower ha haε hv hvε
  refine ⟨J₀,K₀,k₀,J₁,K₁,k₁,hk₀,hk₁,?_⟩
  filter_upwards [h₀,h₁,eventually_ge_atTop (12:ℕ)] with N h₀N h₁N hN
  intro r i g hg h T hw C
  obtain ⟨τ,M,hM,hSpoke⟩ := h₀N r i g hg
  obtain ⟨σ,L,hL,hFace⟩ := h₁N r i g hg
  refine ⟨τ,M,hM,?_⟩
  intro t ht hts X d₀ d₁ θ
  obtain ⟨hD1,hD2,_,_,_⟩ := native_moving_stripe_pointwise N hN i hg.1.1.1.1
  have hD : 0<h := zero_lt_one.trans_le hD1
  have hN3 : (3:ℝ)≤N := by exact_mod_cast (show 3≤N by omega)
  have hLog : 0≤Real.log (N:ℝ) := Real.log_nonneg (by linarith)
  have hTlog : t≤Real.log (N:ℝ) := hts.trans (effective_anchor_horizon_log hN3 hD hD2)
  have hX : 1≤X := by unfold X; linarith
  have htX : 2*t≤X := by unfold X; linarith
  have hEq : (fun e=>effectiveCavityPhaseRatio C σ L h (degreeGateNormHorizon h) e)=θ := by
    funext e s
    exact effective_cavity_phase_profile_unique C σ τ L M hL hM hD e s
  let S₀ := effectiveProxyEqualSignedLongB N h J₀ k₀
  let S₁ := effectiveProxyEqualSignedLongB N h J₁ k₁
  let P₀ := effectiveProxyEqualSignedLongP N K₀
  let P₁ := effectiveProxyEqualSignedLongP N K₁
  have hS₀ : 0≤S₀ := by unfold S₀ effectiveProxyEqualSignedLongB; positivity
  have hS₁ : 0≤S₁ := by unfold S₁ effectiveProxyEqualSignedLongB; positivity
  have hP₀ : 0≤P₀ := by unfold P₀ effectiveProxyEqualSignedLongP; positivity
  have hP₁ : 0≤P₁ := by unfold P₁ effectiveProxyEqualSignedLongP; positivity
  let b₀ := (32*S₀*(P₀+(d₀:ℝ)*X^d₀))*X^(d₀+1)*Real.exp t
  let b₁ := (4*S₁*(P₁+(d₁:ℝ)*X^d₁))*X^d₁*Real.exp t
  have hB : 0≤b₀+b₁ := by unfold b₀ b₁; positivity
  refine (effective_actual_prefix_sum_anchors hg _ hB ?_).trans_eq ?_
  · intro u
    let A := effectivePhysicalLink g u h
    let F (η : CutEdge g→ℝ→ℝ) := fun s=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u)
      (effectiveWeightedLink A (effectivePhysicalArrivalRatio g u η s) (effectivePhysicalRimRatio g u η s))
    let B := fun x y=>h*A x y
    let R := effectiveNativeRimMatrix g u h θ
    let H := effectiveNormalizedSpokeCentre R
      (fun x : effectivePhysicalSpoke g u=>fun s=>Real.exp (-s)*θ x.val s)
    have hSp : effectiveNativeMixedSpokeScore (F θ) B H k₀ t t≤
        (32*S₀*(P₀*(t^d₀/(d₀.factorial:ℝ))+effectiveHeadBudget 2 0 t d₀*(t^d₀/(d₀.factorial:ℝ))))*
          min (t*(Real.exp t-1)) (t*(Real.exp t-1)) := hSpoke u t t ht ht hts hts
    let η := (fun e=>effectiveCavityPhaseRatio C σ L h (degreeGateNormHorizon h) e)
    have hFa : effectiveNativeMixedFaceScore (F η) B
        (fun s=>Real.exp s • effectiveNativeRimMatrix g u h η s) k₁ t t≤
        (4*S₁*(P₁*(t^d₁/(d₁.factorial:ℝ))+effectiveHeadBudget 2 0 t d₁*(t^d₁/(d₁.factorial:ℝ))))*
          (Real.exp (min t t)-1) := hFace u t t ht ht hts hts
    have hEta : η=θ := hEq
    rw [hEta,min_self] at hFa
    change effectiveNativeMixedSpokeScore (F θ) B H k₀ t t+
      effectiveNativeMixedFaceScore (F θ) B (fun s=>Real.exp s • R s) k₁ t t ≤ _
    exact add_le_add
      (hSp.trans (effective_proxy_equal_time_signed_spoke_cost ht hX htX hS₀ hP₀ d₀))
      (hFa.trans (effective_proxy_equal_time_signed_face_cost ht hX htX hS₁ hP₁ d₁))
  · unfold b₀ b₁ S₀ S₁ P₀ P₁
    ring

#print axioms effective_proxy_native_occupied_signed_equal_long_after
end
end JSP960.TrueFourCycle
