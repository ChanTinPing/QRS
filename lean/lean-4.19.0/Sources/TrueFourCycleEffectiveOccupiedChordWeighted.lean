module

public import TrueFourCycleEffectiveOccupiedChordNative
public import TrueFourCycleEffectiveMixedShortNativeGate
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 1400000 in
theorem effective_growing_weighted_chord_prefix_mean {A a : ℝ} (hA : 0≤A) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, ((2*(r+3)+1:ℕ):ℝ)≤A*(Real.log (N:ℝ))^2 →
      let h := lowerCommonD N
      let H := lowerCommonSteps N
      let p := lowerCommonP N
      ∀ C : ℝ,0≤C →
      ∀ w : Graph→effectiveWheelChordRoster N r→ℝ,
      (∀ G x, |w G x|≤C/h^(r+2)) →
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G=>∑ x,hostSeedIndicator (effectiveWheelChordEdges x) G*|w G x|)
        H 0 (physicalCompleteGraph N) ≤ 2*((r+3:ℕ):ℝ)^2*(N:ℝ)*h*p*C := by
  filter_upwards [effective_growing_chord_wheel_native_prefix_mean hA ha,
    eventually_ge_atTop (12:ℕ)] with N hMean hN
  intro r hr h H p C hC w hw
  have hh : 0<h := by
    have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hco := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) H le_rfl
    unfold h
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    exact (Real.rpow_pos_of_pos hn _).trans_le hco.2.2.1
  let B := C/h^(r+2)
  have hB : 0≤B := by unfold B; positivity
  have hDom (G : Graph) : (∑ x,hostSeedIndicator (effectiveWheelChordEdges x) G*|w G x|) ≤
      B*effectiveCountChordedWheels N r G := by
    unfold effectiveCountChordedWheels
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _=>?_
    have hI : 0≤hostSeedIndicator (effectiveWheelChordEdges x) G := by
      unfold hostSeedIndicator
      split <;> norm_num
    exact (mul_le_mul_of_nonneg_left (hw G x) hI).trans_eq (mul_comm _ _)
  have ht := guardedHostMean_mono (physicalCompleteOffers N) (t4ActualGood N a) _ _ hDom
    H 0 (physicalCompleteGraph N)
  refine ht.trans ?_
  rw [guardedHostMean_mul]
  have hb := mul_le_mul_of_nonneg_left (hMean r hr) hB
  refine hb.trans_eq ?_
  change C/h^(r+2)*(2*((r+3:ℕ):ℝ)^2*(N:ℝ)*h^(r+3)*p)=_
  rw [show r+3=(r+2)+1 by omega,pow_succ]
  field_simp [hh.ne']; ring

#print axioms effective_growing_weighted_chord_prefix_mean
end
end JSP960.TrueFourCycle

