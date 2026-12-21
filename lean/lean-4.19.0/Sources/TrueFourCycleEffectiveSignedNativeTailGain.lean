module

public import TrueFourCycleEffectiveSignedNativeTail
public import TrueFourCycleEffectiveSignedTailScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 5100000 in
theorem effective_native_occupied_signed_tail_gain {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∃ K : ℕ,∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let C := physicalCatalog g T hw
      ∃ τ : CutFace T, ∃ M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)),
        Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        ∀ (u : GraphVertex g) (α β : ℝ),0≤α→α≤β→β≤degreeGateNormHorizon h→
          let θ := fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e
          let A := effectivePhysicalLink g u h
          let W₀ := fun _ : ℝ=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) A
          let W := fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u)
            (effectiveWeightedLink A (effectivePhysicalArrivalRatio g u θ t)
              (effectivePhysicalRimRatio g u θ t))
          ∀ (H : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ)
            (Q : ℝ), 0≤Q → (∀ j,columnAbs H j≤Q) →
            (N:ℝ)^(8192*v)*effectiveOccupiedAbs (fun x y=>h*A x y)
              ((effectiveSignedLeftTail W K α β-effectiveSignedLeftTail W₀ K α β)*H)≤
              (4*h)*(8*(1+(K:ℝ)*10^K))*((β-α)^(K+1)/((K+1).factorial:ℝ))*
                (N:ℝ)^(-canonicalBFLGamma/10)*Q := by
  obtain ⟨K,hK⟩ := effective_native_occupied_signed_tail ha haε hv hvε
  refine ⟨K,?_⟩
  filter_upwards [hK,effective_signed_tail_margin_power K hv hvε,
    effective_core_physical_numbers hv hvε] with N hK hScalar hNum
  intro r i g hg h T hw C
  obtain ⟨τ,M,hM,hK⟩ := hK r i g hg
  refine ⟨τ,M,hM,?_⟩
  intro u α β hα hab hβ θ A W₀ W H Q hQ₀ hQ
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  have hh : 0≤h := (hNum i hi).1.le
  let X := (N:ℝ)^v
  let ζ := nativeDegreeMovingStripe N i
  let ρ := 3000*X^3*ζ
  let F : ℝ := ((β-α)^(K+1)/((K+1).factorial:ℝ))
  let C₀ : ℝ := 8*(1+(K:ℝ)*10^K)
  let L : ℝ := ((1+2*ρ)^(K+1)-1)*(2*X)+12000*X^5*ζ*(β-α)
  let E := effectiveOccupiedAbs (fun x y=>h*A x y)
    ((effectiveSignedLeftTail W K α β-effectiveSignedLeftTail W₀ K α β)*H)
  have hRnon : 0≤ρ := by
    have hBand : 0≤2200*X^3*ζ := (hNum i hi).2.2.2.2.1
    unfold ρ
    nlinarith only [hBand]
  have hA₀ : (1+2*ρ)^(K+1)≤2 := (hScalar i hi).1
  have hA₁ : (N:ℝ)^(8192*v)*L≤(N:ℝ)^(-canonicalBFLGamma/10) :=
    (hScalar i hi).2 α β hα hab hβ
  have hE := hK u α β hα hab hβ H Q hQ₀ hQ
  change E≤(2*h)*((1+2*ρ)^(K+1)*C₀)*F*L*Q at hE
  have hF : 0≤F := by
    unfold F
    have : 0≤β-α := sub_nonneg.mpr hab
    positivity
  have hC₀ : 0≤C₀ := by unfold C₀; positivity
  have hπ : 0≤(N:ℝ)^(8192*v) := by positivity
  have hZ : 0≤(N:ℝ)^(-canonicalBFLGamma/10) := by positivity
  calc
    _ ≤ (N:ℝ)^(8192*v)*((2*h)*((1+2*ρ)^(K+1)*C₀)*F*L*Q) :=
      mul_le_mul_of_nonneg_left hE hπ
    _ = ((2*h)*C₀*F*Q)*((1+2*ρ)^(K+1)*((N:ℝ)^(8192*v)*L)) := by ring
    _ ≤ ((2*h)*C₀*F*Q)*(2*(N:ℝ)^(-canonicalBFLGamma/10)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hA₁ (by positivity)).trans (mul_le_mul_of_nonneg_right hA₀ hZ)) (by positivity)
    _ = _ := by unfold C₀ F; ring

#print axioms effective_native_occupied_signed_tail_gain
end
end JSP960.TrueFourCycle
