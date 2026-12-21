module

public import Response.SAT.BlindTaylor
public import Response.SATSign.FaceHighDualActual
@[expose] public section

namespace Response.SAT.Blind
open MeasureTheory Finset Filter Set intervalIntegral
open Response.ER (UnitInterval Law)
open Response.SATSign (actualPairMoment actualPriorPairMoment lawMoment)

noncomputable def bridgeWeight (z Z r : ℝ) := (1-r)*(Z-z)^2

noncomputable def bridgeFeature (s t : ℕ) (z Z r : ℝ) :=
  ((s:ℝ)+2)*(s+1)*(bridgePoint z Z r)^s*z^t

/-- The original direction Y is a positive continuous mixture of jets.
The joint calibration kills the linear term before any Taylor estimate. -/
theorem positive_direction {ρ : Law} {Γ : ChannelLaw} (h : Calibrated ρ Γ) (s t : ℕ) :
    ((mixed Γ (s+2) t)^2-(lawMoment ρ (s+2+t))^2) =
      ∫ u:Input,(∫ r in (0:ℝ)..1,bridgeWeight (1-u.1.val) (1-u.2.val) r*
          bridgeFeature s t (1-u.1.val) (1-u.2.val) r) ∂(pushPair avoid_cont Γ Γ).toMeasure := by
  let W := pushPair avoid_cont Γ Γ
  let z (u : Input) := 1-u.1.val
  let Z (u : Input) := 1-u.2.val
  let G (a : UnitInterval) := ((s:ℝ)+2)*(1-a.val)^(s+1)*(1-a.val)^t
  let A (u : Input) := (Z u)^(s+2)*(z u)^t
  let B (u : Input) := (z u)^(s+2+t)
  let C (u : Input) := (Z u-z u)*G u.1
  have hG : Continuous G := by unfold G; fun_prop
  have hA : Continuous A := by unfold A Z z; fun_prop
  have hB : Continuous B := by unfold B z; fun_prop
  have hC : Continuous C := by unfold C Z z; fun_prop
  have hAdj : ∀ u:Input,
      (∫ r in (0:ℝ)..1,bridgeWeight (z u) (Z u) r*bridgeFeature s t (z u) (Z u) r)=
       A u-B u-C u := by
    intro u
    unfold bridgeWeight bridgeFeature
    have he (r : ℝ) : (1-r)*(Z u-z u)^2*(((s:ℝ)+2)*(↑s+1)*(bridgePoint (z u) (Z u) r)^s*(z u)^t)=
        ((1-r)*(Z u-z u)^2*((s:ℝ)+2)*(s+1)*(bridgePoint (z u) (Z u) r)^s)*(z u)^t := by ring
    simp only [he,intervalIntegral.integral_mul_const,bridgeTaylor]
    unfold A B C G z
    rw [pow_add]
    ring
  change _=∫ u:Input, (∫ r in (0:ℝ)..1,bridgeWeight (z u) (Z u) r*bridgeFeature s t (z u) (Z u) r) ∂W.toMeasure
  simp only [hAdj]
  change _=∫ u:Input,(A-B) u-C u ∂W.toMeasure
  rw [integral_sub ((compact_int hA).sub (compact_int hB)) (compact_int hC)]
  simp only [Pi.sub_apply]
  rw [integral_sub (compact_int hA) (compact_int hB)]
  have hc := h.push h avoid_cont avoid_affine
  have hAllB : (∫ u:Input,B u ∂W.toMeasure)=(lawMoment ρ (s+2+t))^2 := by
    have he : Continuous (fun a:UnitInterval=>(1-a.val)^(s+2+t)) := by fun_prop
    exact ((hc _ he).1).trans (actualPriorPairMoment ρ _)
  have hAllC : (∫ u:Input,C u ∂W.toMeasure)=0 := by
    have he (u : Input) : C u=u.1.val*G u.1-u.2.val*G u.1 := by unfold C z Z; ring
    simp only [he]
    rw [integral_sub (compact_int (by fun_prop)) (compact_int (by fun_prop)),
      (hc _ hG).2,(hc _ (show Continuous (fun a:UnitInterval=>a.val*G a) by fun_prop)).1,sub_self]
  have hAlla : (∫ u:Input,A u ∂W.toMeasure)=(mixed Γ (s+2) t)^2 := by
    unfold A Z z W
    simpa only [mul_comm] using (actualPairMoment Γ (s+2) t)
  rw [hAlla,hAllB,hAllC,sub_zero]

#print axioms positive_direction
end Response.SAT.Blind
