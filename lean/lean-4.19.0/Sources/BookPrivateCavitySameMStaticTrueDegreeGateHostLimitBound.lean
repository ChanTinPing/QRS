module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostCurvatureLimit
public import BookPrivateCavitySameMStaticTrueDegreeGateHostFiniteStates
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def degreeGatePrefixMainCurvCap (N J : ℕ) (c p h H : ℝ) : ℝ :=
  16*Real.exp 4*H*degreeGateModelQ h 1*degreeGateWindowPoly J *
    ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2) * (1+2*h)^2

def degreeGatePrefixTailCurvCap (N J L : ℕ) (h H : ℝ) : ℝ :=
  32*Real.exp 16*H*degreeGateModelQ h 1*(N:ℝ)^2*(L:ℝ)*(1/2:ℝ)^J*(1+2*h)^8

theorem degree_gate_prefix_limiting_absolute {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ J : ℕ,
      (2+2*(J:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ L : ℕ, (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) i≤L →
      let p := degreeAuxMass N i/degreeAuxMass N 0
      (N:ℝ)*p^2 ≤ L →
      ∀ (h H ζ η : ℝ), 0<h → 0≤H → 0≤ζ → 0≤η →
      H^2=1+ζ → (L:ℝ)=h*(1+η) → degreeGateNormHorizon h*(ζ+η+ζ*η)≤1 →
      ∀ (b : ℝ≥0∞) [Fact (b≤1)],
      (∀ G,t4ActualGood N a i G → ∃ q,DegreeGatePhysicalRowCal N q G b h H) →
      ∀ base : Offer,
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => degreeGatePhysicalCurvLimitAbs N G base b.toReal)
        i 0 (physicalCompleteGraph N) ≤
        degreeGatePrefixMainCurvCap N J c p h H + degreeGatePrefixTailCurvCap N J L h H := by
  filter_upwards [degree_gate_native_window_abs_mean hc hca hcw hcm K] with N hM
  intro i hi J hJ L hL p hp h H ζ η hh hH hζ hη hHZ hLη hSmall b hb hCal base
  obtain ⟨q,hQ⟩ := degree_gate_common_finite_row_depth N i a b h H hCal
  let A := physicalCompleteOffers N
  let good := t4ActualGood N a
  let G₀ := physicalCompleteGraph N
  let B := degreeGatePrefixMainCurvCap N J c p h H
  let C := degreeGatePrefixTailCurvCap N J L h H
  have hbReal : b.toReal∈Set.Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hb.out⟩
  have hMain (d : ℕ) (hd : q+J+1≤d) :
      guardedHostMean A good (fun G=> 2*degreeGateNativeWindowAbs N d J G 1 b.toReal) i 0 G₀≤B := by
    rw [guardedHostMean_mul]
    have h0 := hM i hi J hJ L hL hp d q hd 1 h H ζ η (by norm_num) hh hH hζ hη hHZ hLη hSmall b hQ base
    exact (mul_le_mul_of_nonneg_left h0 (by norm_num : (0:ℝ)≤2)).trans_eq (by unfold B degreeGatePrefixMainCurvCap; ring)
  have hC : 0≤C := by
    unfold C degreeGatePrefixTailCurvCap degreeGateModelQ
    positivity
  have hMid (d : ℕ) :
      guardedHostMean A good (fun G=>2*degreeGateNativeLongMiddleAbs N d q J G 1 b.toReal) i 0 G₀≤C := by
    refine (degree_gate_guarded_mean_mono_terminal A good
      _ (fun _=>C*1) i 0 G₀ (fun G hG => ?_)).trans ?_
    · have hG' : good i G := by simpa using hG
      have hm := degree_gate_native_long_middle_abs N d q J L G 1 h H ζ η b (by norm_num)
        hh hH hζ hη hHZ hLη hSmall (hQ G hG') (degree_gate_native_host_row_bound N a i L G hG' hL)
      exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤2)).trans_eq (by unfold C degreeGatePrefixTailCurvCap; ring)
    · rw [guardedHostMean_mul]
      exact (mul_le_mul_of_nonneg_left (degree_gate_guarded_mean_one_le A good i 0 G₀) hC).trans_eq (mul_one C)
  let F := fun d G => degreeGatePhysicalNativeCurvAbs N d G 1 b.toReal
  let E := fun d G => degreeGatePhysicalDeepCurvAbs N d q G 1 b.toReal
  have hF := degree_gate_guarded_mean_tendsto_pointwise A good F
    (fun G=>degreeGatePhysicalCurvLimitAbs N G base b.toReal)
    (fun G=>degree_gate_physical_curv_limit_abs_tendsto N G base b.toReal hbReal) i 0 G₀
  have hE := degree_gate_guarded_mean_tendsto_pointwise A good E (fun _=>0)
    (fun G=>degree_gate_physical_deep_abs_tendsto N q G 1 (by norm_num) b base) i 0 G₀
  have z0 : guardedHostMean A good (fun _=>0) i 0 G₀=0 := by
    have H := guardedHostMean_mul A good (fun _=>1) 0 i 0 G₀
    simpa using H
  rw [z0] at hE
  have hConst : Tendsto (fun _ : ℕ => B+C) atTop (𝓝 (B+C)) := tendsto_const_nhds
  have hR := hConst.add hE
  rw [add_zero] at hR
  apply le_of_tendsto_of_tendsto hF hR
  filter_upwards [eventually_ge_atTop (q+J+1)] with d hd
  have hPart := degree_gate_guarded_mean_mono_terminal A good (F d)
    (fun G => (2*degreeGateNativeWindowAbs N d J G 1 b.toReal+
      2*degreeGateNativeLongMiddleAbs N d q J G 1 b.toReal)+E d G)
    i 0 G₀ (fun G _=>degree_gate_physical_curv_abs_partition N d q J G 1 b.toReal hd)
  rw [degree_gate_guarded_mean_add,degree_gate_guarded_mean_add] at hPart
  exact hPart.trans (add_le_add_right (add_le_add (hMain d hd) (hMid d)) _)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
